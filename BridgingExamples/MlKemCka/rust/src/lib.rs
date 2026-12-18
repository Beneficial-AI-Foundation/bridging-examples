//! Two parties derive a new 32-byte secret from each message, using spqr's incremental ML-KEM-768.
//!
//! KEM, from spqr's `src/incremental_mlkem768.rs`. libcrux stays opaque.
//! - `generate`: draws 64 bytes. Returns the public key (`hdr`, `ek`) and `dk`.
//! - `encaps1`: draws 32 bytes. From `hdr`, returns `ct1`, the state and the secret.
//! - `encaps2`: from `ek` and the state, returns `ct2`.
//! - `decaps`: from `dk`, `ct1` and `ct2`, returns the secret.
//!
//! Protocol: `kemCKA.scheme` of SecureMessaging, with encapsulation in two stages.
//! - `init`: party A gets the public key, party B the decapsulation key.
//! - `send`: encapsulates to the other party's key and generates a new key pair.
//! - `recv`: decapsulates and keeps the other party's new public key.
//!
//! Left out from spqr: authentication, `ek_matches_header`, the `hax_lib` clauses,
//! the workaround for libcrux issue 1275, and the size constants.

use libcrux_ml_kem::mlkem768::incremental;
use rand::{CryptoRng, Rng};

pub type Secret = Vec<u8>;
pub type Ciphertext1 = Vec<u8>;
pub type EncapsulationState = Vec<u8>;
pub type Ciphertext2 = Vec<u8>;
pub type Header = Vec<u8>;
pub type EncapsulationKey = Vec<u8>;
pub type DecapsulationKey = Vec<u8>;

pub struct Keys {
    pub ek: EncapsulationKey,
    pub dk: DecapsulationKey,
    pub hdr: Header,
}

/// Generate a new keypair and associated header.
pub fn generate<R: Rng + CryptoRng>(rng: &mut R) -> Keys {
    let mut randomness = [0u8; libcrux_ml_kem::KEY_GENERATION_SEED_SIZE];
    rng.fill_bytes(&mut randomness);
    let k = incremental::KeyPairCompressedBytes::from_seed(randomness);
    Keys {
        hdr: k.pk1().to_vec(),
        ek: k.pk2().to_vec(),
        dk: k.sk().to_vec(),
    }
}

/// Encapsulate with header to get initial ciphertext.
pub fn encaps1<R: Rng + CryptoRng>(
    hdr: &Header,
    rng: &mut R,
) -> (Ciphertext1, EncapsulationState, Secret) {
    let mut randomness = [0u8; libcrux_ml_kem::SHARED_SECRET_SIZE];
    rng.fill_bytes(&mut randomness);
    let mut state = vec![0u8; incremental::encaps_state_len()];
    let mut ss = vec![0u8; libcrux_ml_kem::SHARED_SECRET_SIZE];
    let ct1 = incremental::encapsulate1(hdr.as_slice(), randomness, &mut state, &mut ss);
    (
        ct1.expect("should only fail based on sizes, all sizes should be correct")
            .value
            .to_vec(),
        state,
        ss,
    )
}

/// Encapsulate with header and EK.
pub fn encaps2(ek: &EncapsulationKey, es: &EncapsulationState) -> Ciphertext2 {
    let ct2 = incremental::encapsulate2(
        es.as_slice().try_into().expect("size should be correct"),
        ek.as_slice().try_into().expect("size should be correct"),
    );
    ct2.value.to_vec()
}

/// Decapsulate ciphertext to get shared secret.
pub fn decaps(dk: &DecapsulationKey, ct1: &Ciphertext1, ct2: &Ciphertext2) -> Secret {
    let ct1 = incremental::Ciphertext1 {
        value: ct1.as_slice().try_into().expect("size should be correct"),
    };
    let ct2 = incremental::Ciphertext2 {
        value: ct2.as_slice().try_into().expect("size should be correct"),
    };
    incremental::decapsulate_compressed_key(
        dk.as_slice().try_into().expect("size should be correct"),
        &ct1,
        &ct2,
    )
    .to_vec()
}

/// What a party holds between two messages.
pub enum State {
    /// The other party's public key. The party sends next.
    SendReady { hdr: Header, ek: EncapsulationKey },
    /// The party's own decapsulation key. The party receives next.
    RecvReady { dk: DecapsulationKey },
}

/// A ciphertext for the receiver's key, and the sender's next public key.
pub struct Message {
    pub ct1: Ciphertext1,
    pub ct2: Ciphertext2,
    pub hdr: Header,
    pub ek: EncapsulationKey,
}

/// Generate the first key pair. Party A gets the public key and sends first. Party B gets the
/// decapsulation key.
pub fn init<R: Rng + CryptoRng>(rng: &mut R) -> (State, State) {
    let keys = generate(rng);
    (
        State::SendReady {
            hdr: keys.hdr,
            ek: keys.ek,
        },
        State::RecvReady { dk: keys.dk },
    )
}

/// Encapsulate to the other party's public key and generate the next key pair.
pub fn send<R: Rng + CryptoRng>(st: &State, rng: &mut R) -> Option<(Secret, Message, State)> {
    match st {
        State::SendReady { hdr, ek } => {
            let (ct1, es, key) = encaps1(hdr, rng);
            let ct2 = encaps2(ek, &es);
            let keys = generate(rng);
            Some((
                key,
                Message {
                    ct1,
                    ct2,
                    hdr: keys.hdr,
                    ek: keys.ek,
                },
                State::RecvReady { dk: keys.dk },
            ))
        }
        State::RecvReady { .. } => None,
    }
}

/// Decapsulate the ciphertext and keep the other party's next public key.
pub fn recv(st: &State, msg: Message) -> Option<(Secret, State)> {
    match st {
        State::RecvReady { dk } => {
            let key = decaps(dk, &msg.ct1, &msg.ct2);
            Some((
                key,
                State::SendReady {
                    hdr: msg.hdr,
                    ek: msg.ek,
                },
            ))
        }
        State::SendReady { .. } => None,
    }
}

#[cfg(test)]
mod test {
    use super::*;
    use rand::RngCore;

    /// A test generator: a 64-bit xorshift. It is not secure and is only for this test.
    struct TestRng(u64);

    impl RngCore for TestRng {
        fn next_u32(&mut self) -> u32 {
            self.next_u64() as u32
        }
        fn next_u64(&mut self) -> u64 {
            self.0 ^= self.0 << 13;
            self.0 ^= self.0 >> 7;
            self.0 ^= self.0 << 17;
            self.0
        }
        fn fill_bytes(&mut self, dst: &mut [u8]) {
            for b in dst.iter_mut() {
                *b = self.next_u64() as u8;
            }
        }
    }

    impl CryptoRng for TestRng {}

    #[test]
    fn three_rounds_agree() {
        let mut rng = TestRng(0x2545_f491_4f6c_dd1d);
        // Party A sends first. After each message, the roles swap.
        let (mut sender, mut receiver) = init(&mut rng);
        for _ in 0..3 {
            assert!(send(&receiver, &mut rng).is_none());
            let (key_s, msg, sender_next) = send(&sender, &mut rng).expect("send");
            let (key_r, receiver_next) = recv(&receiver, msg).expect("recv");
            assert_eq!(key_s, key_r);
            assert_eq!(key_s.len(), 32);
            sender = receiver_next;
            receiver = sender_next;
        }
    }
}

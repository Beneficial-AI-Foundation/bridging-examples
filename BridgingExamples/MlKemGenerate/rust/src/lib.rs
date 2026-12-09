//! Key generation for incremental ML-KEM-768: `generate` from spqr's
//! `src/incremental_mlkem768.rs`, with the part of libcrux-ml-kem 0.0.10 that it calls.
//!
//! `generate` and `Keys` are spqr's code. `KeyPairCompressedBytes` and its accessors are
//! libcrux's code (`src/mlkem.rs`, module `mlkem768::incremental`), with the ML-KEM-768 sizes as
//! literals. The one change is `from_seed`: libcrux derives the key pair in the associated
//! function `KeyPairCompressedBytes::from_seed`. Here the derivation is the `FromSeed` trait, so
//! the extracted code keeps it opaque, and `generate` takes the implementation as the type
//! parameter `K`. See `docs/mlkem-generate-design.md` for the reasons.

use rand::{CryptoRng, Rng};

/// `libcrux_ml_kem::KEY_GENERATION_SEED_SIZE`.
pub const KEY_GENERATION_SEED_SIZE: usize = 64;
/// libcrux's `RANKED_BYTES_PER_RING_ELEMENT` for ML-KEM-768.
const RANKED_BYTES_PER_RING_ELEMENT: usize = 1152;
/// libcrux's `SECRET_KEY_SIZE` for ML-KEM-768, also `key_pair_compressed_len()`.
pub const SECRET_KEY_SIZE: usize = 2400;

/// The header size, libcrux's `pk1_len()`.
pub const HEADER_SIZE: usize = 64;
/// The encapsulation key size, libcrux's `pk2_len()`.
pub const ENCAPSULATION_KEY_SIZE: usize = RANKED_BYTES_PER_RING_ELEMENT;

pub type Header = Vec<u8>;
pub type EncapsulationKey = Vec<u8>;
pub type DecapsulationKey = Vec<u8>;

/// An encoded, compressed, incremental key pair.
///
/// Layout: dk | (t | ⍴) | H(ek) | z
pub struct KeyPairCompressedBytes {
    value: [u8; SECRET_KEY_SIZE],
}

/// The key derivation of libcrux's `KeyPairCompressedBytes::from_seed`: the bytes of the key
/// pair that the seed determines.
pub trait FromSeed {
    /// Derive the key pair bytes from the seed.
    fn from_seed(randomness: [u8; KEY_GENERATION_SEED_SIZE]) -> [u8; SECRET_KEY_SIZE];
}

impl KeyPairCompressedBytes {
    /// Generate a new key pair from the seed, with the derivation `K`.
    pub fn from_seed<K: FromSeed>(randomness: [u8; KEY_GENERATION_SEED_SIZE]) -> Self {
        Self {
            value: K::from_seed(randomness),
        }
    }

    /// Get the PK1 bytes from the serialized key pair bytes
    pub fn pk1(&self) -> &[u8; HEADER_SIZE] {
        // The unwrap here is ok because that's exactly what we take
        // and we know that `self.value` is long enough.
        const START: usize = 2 * RANKED_BYTES_PER_RING_ELEMENT;
        <&[u8; HEADER_SIZE]>::try_from(&self.value[START..START + HEADER_SIZE]).unwrap()
    }

    /// Get the PK2 bytes from the serialized key pair bytes
    pub fn pk2(&self) -> &[u8; ENCAPSULATION_KEY_SIZE] {
        // The unwrap here is ok because that's exactly what we take
        // and we know that `self.value` is long enough.
        const START: usize = RANKED_BYTES_PER_RING_ELEMENT;
        <&[u8; ENCAPSULATION_KEY_SIZE]>::try_from(
            &self.value[START..START + ENCAPSULATION_KEY_SIZE],
        )
        .unwrap()
    }

    /// Get the serialized private for decapsulation.
    pub fn sk(&self) -> &[u8; SECRET_KEY_SIZE] {
        &self.value
    }
}

pub struct Keys {
    pub ek: EncapsulationKey,
    pub dk: DecapsulationKey,
    pub hdr: Header,
}

/// Generate a new keypair and associated header.
///
/// spqr states the postcondition `hdr.len() == HEADER_SIZE && ek.len() == ENCAPSULATION_KEY_SIZE
/// && dk.len() == 2400` as a `hax_lib::ensures` clause. The Lean spec states it.
pub fn generate<K: FromSeed, R: Rng + CryptoRng>(rng: &mut R) -> Keys {
    let mut randomness = [0u8; KEY_GENERATION_SEED_SIZE];
    rng.fill_bytes(&mut randomness);
    let k = KeyPairCompressedBytes::from_seed::<K>(randomness);
    Keys {
        hdr: k.pk1().to_vec(),
        ek: k.pk2().to_vec(),
        dk: k.sk().to_vec(),
    }
}

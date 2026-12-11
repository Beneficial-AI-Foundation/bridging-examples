import BridgingExamples.EtM.Aeneas
import Common.Result
import Common.Metadata
import Common.Oracle.Buffers

namespace etm.Spec

open Aeneas Aeneas.Std BridgingExamples BridgingExamples.Oracle

/-- `keygen` takes the 32 bytes of the encryption key, then the 32 bytes of the MAC key, from the
generator, in state `rng`.

Postconditions:

    keygen(rng) =
      (rng1, enc_key) ← fill_bytes(rng, 32)
      (rng2, mac_key) ← fill_bytes(rng1, 32)
      return ((enc_key, mac_key), rng2)
-/
@[spec_for keygen]
theorem keygen_spec {R : Type} (inst : rand_core.RngCore R) (rng : R) :
    keygen inst rng =
    (do
      let (rng1, enc_key) ← inst.fill_bytes rng (zeros 32#usize)
      let (rng2, mac_key) ← inst.fill_bytes rng1 (zeros 32#usize)
      pure ({ enc_key := arrayOf 32#usize enc_key, mac_key := arrayOf 32#usize mac_key },
        rng2)) := by
  simp only [keygen, lift, Array.to_slice_mut, Aeneas.Std.bind_ok, uncurry_eq, zeros, arrayOf,
    pure_tc_eq]

/-- `encrypt` takes the 12 bytes of the nonce from the generator, in state `rng`, encrypts
`message` under the nonce, and authenticates the nonce and the ciphertext.

Postconditions:

    encrypt(rng, keys, message) =
      (rng1, nonce) ← fill_bytes(rng, 12)
      body ← cipher.encrypt(keys.enc_key, nonce, message)
      tag ← mac.authenticate(keys.mac_key, nonce, body)
      return ((nonce, body, tag), rng1)
-/
@[spec_for encrypt]
theorem encrypt_spec {R E M : Type} (inst : rand_core.RngCore R) (cipherInst : Cipher E)
    (macInst : Mac M) (rng : R) (cipher : E) (mac : M) (keys : Keys)
    (message : Array U8 16#usize) :
    encrypt inst cipherInst macInst rng cipher mac keys message =
    (do
      let (rng1, filled) ← inst.fill_bytes rng (zeros 12#usize)
      let nonce := arrayOf 12#usize filled
      let body ← cipherInst.encrypt cipher keys.enc_key nonce message
      let tag ← macInst.authenticate mac keys.mac_key nonce body
      pure ({ nonce, body, tag }, rng1)) := by
  simp only [encrypt, lift, Array.to_slice_mut, Aeneas.Std.bind_ok, uncurry_eq, zeros, arrayOf,
    pure_tc_eq]

/-- `decrypt` checks the tag, then decrypts. It returns `none` if the tag is wrong.

Postconditions:

    decrypt(keys, (nonce, body, tag)) =
      valid ← mac.verify(keys.mac_key, nonce, body, tag)
      if valid: cipher.decrypt(keys.enc_key, nonce, body)
      else: return none
-/
@[spec_for decrypt]
theorem decrypt_spec {E M : Type} (cipherInst : Cipher E) (macInst : Mac M) (cipher : E)
    (mac : M) (keys : Keys) (ciphertext : Ciphertext) :
    decrypt cipherInst macInst cipher mac keys ciphertext =
    (do
      let valid ← macInst.verify mac keys.mac_key ciphertext.nonce ciphertext.body ciphertext.tag
      if valid then cipherInst.decrypt cipher keys.enc_key ciphertext.nonce ciphertext.body
      else pure none) := rfl

end etm.Spec

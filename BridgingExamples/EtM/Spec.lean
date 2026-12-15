import BridgingExamples.EtM.Aeneas
import Common.Result
import Common.Metadata
import Common.Oracle.Buffers

namespace etm.Spec

open Aeneas Aeneas.Std BridgingExamples BridgingExamples.Oracle

/-- The spec program of `keygen`:

    keygen(rng) =
      (rng1, b1) ← fill_bytes(rng, 32)
      (rng2, b2) ← fill_bytes(rng1, 32)
      enc_key := if |b1| = 32 then b1 else [0; 32]
      mac_key := if |b2| = 32 then b2 else [0; 32]
      return ((enc_key, mac_key), rng2)
-/
def keygen {R : Type} (inst : rand_core.RngCore R) (rng : R) : Result (Keys × R) := do
  let (rng1, b1) ← inst.fill_bytes rng (zeros 32#usize)
  let (rng2, b2) ← inst.fill_bytes rng1 (zeros 32#usize)
  let enc_key := Array.from_slice (Array.repeat 32#usize 0#u8) b1
  let mac_key := Array.from_slice (Array.repeat 32#usize 0#u8) b2
  pure ({ enc_key, mac_key }, rng2)

/-- `keygen` returns the same result as `Spec.keygen`. -/
@[spec_for etm.keygen]
theorem keygen_spec {R : Type} (inst : rand_core.RngCore R) (rng : R) :
    etm.keygen inst rng = Spec.keygen inst rng := by
  simp only [etm.keygen, Spec.keygen, lift, Array.to_slice_mut, Aeneas.Std.bind_ok, uncurry_eq,
    zeros, pure_tc_eq]

/-- The spec program of `encrypt`:

    encrypt(rng, cipher, mac, (enc_key, mac_key), message) =
      (rng1, filled) ← fill_bytes(rng, 12)
      nonce := if |filled| = 12 then filled else [0; 12]
      body ← cipher.encrypt(enc_key, nonce, message)
      tag ← mac.authenticate(mac_key, nonce, body)
      return ((nonce, body, tag), rng1)
-/
def encrypt {R E M : Type} (inst : rand_core.RngCore R) (cipherInst : Cipher E) (macInst : Mac M)
    (rng : R) (cipher : E) (mac : M) (keys : Keys) (message : Array U8 16#usize) :
    Result (Ciphertext × R) := do
  let (rng1, filled) ← inst.fill_bytes rng (zeros 12#usize)
  let nonce := Array.from_slice (Array.repeat 12#usize 0#u8) filled
  let body ← cipherInst.encrypt cipher keys.enc_key nonce message
  let tag ← macInst.authenticate mac keys.mac_key nonce body
  pure ({ nonce, body, tag }, rng1)

/-- `encrypt` returns the same result as `Spec.encrypt`. -/
@[spec_for etm.encrypt]
theorem encrypt_spec {R E M : Type} (inst : rand_core.RngCore R) (cipherInst : Cipher E)
    (macInst : Mac M) (rng : R) (cipher : E) (mac : M) (keys : Keys)
    (message : Array U8 16#usize) :
    etm.encrypt inst cipherInst macInst rng cipher mac keys message =
    Spec.encrypt inst cipherInst macInst rng cipher mac keys message := by
  simp only [etm.encrypt, Spec.encrypt, lift, Array.to_slice_mut, Aeneas.Std.bind_ok, uncurry_eq,
    zeros, pure_tc_eq]

/-- The spec program of `decrypt`:

    decrypt(cipher, mac, (enc_key, mac_key), (nonce, body, tag)) =
      valid ← mac.verify(mac_key, nonce, body, tag)
      if valid then return cipher.decrypt(enc_key, nonce, body)
      else return none
-/
def decrypt {E M : Type} (cipherInst : Cipher E) (macInst : Mac M) (cipher : E) (mac : M)
    (keys : Keys) (ciphertext : Ciphertext) : Result (Option (Array U8 16#usize)) := do
  let valid ← macInst.verify mac keys.mac_key ciphertext.nonce ciphertext.body ciphertext.tag
  if valid then cipherInst.decrypt cipher keys.enc_key ciphertext.nonce ciphertext.body
  else pure none

/-- `decrypt` returns the same result as `Spec.decrypt`. -/
@[spec_for etm.decrypt]
theorem decrypt_spec {E M : Type} (cipherInst : Cipher E) (macInst : Mac M) (cipher : E)
    (mac : M) (keys : Keys) (ciphertext : Ciphertext) :
    etm.decrypt cipherInst macInst cipher mac keys ciphertext =
    Spec.decrypt cipherInst macInst cipher mac keys ciphertext := rfl

end etm.Spec

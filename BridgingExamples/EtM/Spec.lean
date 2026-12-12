import BridgingExamples.EtM.Aeneas
import Common.Result
import Common.Metadata
import Common.Oracle.Buffers

namespace etm.Spec

open Aeneas Aeneas.Std BridgingExamples BridgingExamples.Oracle

/-- Fill the 32 bytes of the encryption key, then the 32 bytes of the MAC key, each with one
`fill_bytes` call. -/
def keygen {R : Type} (inst : rand_core.RngCore R) (rng : R) : Result (Keys × R) := do
  let (rng1, enc_key) ← inst.fill_bytes rng (zeros 32#usize)
  let (rng2, mac_key) ← inst.fill_bytes rng1 (zeros 32#usize)
  pure ({ enc_key := arrayOf 32#usize enc_key, mac_key := arrayOf 32#usize mac_key }, rng2)

/-- `keygen` returns the same result as `Spec.keygen`. -/
@[spec_for etm.keygen]
theorem keygen_spec {R : Type} (inst : rand_core.RngCore R) (rng : R) :
    etm.keygen inst rng = Spec.keygen inst rng := by
  simp only [etm.keygen, Spec.keygen, lift, Array.to_slice_mut, Aeneas.Std.bind_ok, uncurry_eq,
    zeros, arrayOf, pure_tc_eq]

/-- Fill the 12 bytes of the nonce with one `fill_bytes` call, encrypt `message` under the nonce,
and authenticate the nonce and the ciphertext. -/
def encrypt {R E M : Type} (inst : rand_core.RngCore R) (cipherInst : Cipher E) (macInst : Mac M)
    (rng : R) (cipher : E) (mac : M) (keys : Keys) (message : Array U8 16#usize) :
    Result (Ciphertext × R) := do
  let (rng1, filled) ← inst.fill_bytes rng (zeros 12#usize)
  let nonce := arrayOf 12#usize filled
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
    zeros, arrayOf, pure_tc_eq]

/-- Check the tag, then decrypt. Return `none` if the tag is wrong. -/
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

import BridgingExamples.Commitment.Aeneas
import Common.Metadata

namespace commitment.Spec

open Aeneas Aeneas.Std BridgingExamples

/-- `fill_bytes` succeeds and returns a buffer of the same length as the buffer it is given. -/
@[assumption_for rand_core.RngCore.fill_bytes]
def fill_bytes_spec {R : Type} (inst : rand_core.RngCore R) : Prop :=
  ∀ rng buffer,
    inst.fill_bytes rng buffer ⦃ (_, filled) => filled.length = buffer.length ⦄

/-- `hash` computes the function `Hash`. -/
@[assumption_for ByteHash]
def ByteHash_spec {H : Type} (hashInst : ByteHash H) (self : H) (Hash : U8 → U8 → U8) : Prop :=
  ∀ message salt,
    hashInst.hash self message salt ⦃ c => c = Hash message salt ⦄

/-- `commit(message)` returns `(c, (message, salt))` with `c = Hash(message, salt)`. -/
@[step, spec_for commitment.commit]
theorem commit_spec {H R : Type} (hashInst : ByteHash H) (inst : rand_core.RngCore R)
    (self : H) {Hash} (hhash : ByteHash_spec hashInst self Hash)
    (h : fill_bytes_spec inst) (rng : R) (message : U8) :
    commitment.commit hashInst inst self rng message
    ⦃ ((c, opening), _) => opening.message = message ∧ c = Hash message opening.salt ⦄ := by
  unfold fill_bytes_spec at h
  unfold ByteHash_spec at hhash
  unfold commitment.commit
  step*

/-- `verify(c, (message, salt))` returns whether `c = Hash(message, salt)`. -/
@[step, spec_for commitment.verify]
theorem verify_spec {H : Type} (hashInst : ByteHash H) (self : H) {Hash}
    (hhash : ByteHash_spec hashInst self Hash) (c : U8) (opening : Opening) :
    commitment.verify hashInst self c opening
    ⦃ valid => valid = decide (c = Hash opening.message opening.salt) ⦄ := by
  unfold ByteHash_spec at hhash
  unfold commitment.verify
  step*

/-- `verify(commit(message)) = true`. -/
@[spec_for commitment.commit commitment.verify]
theorem commit_verify {H R : Type} (hashInst : ByteHash H) (inst : rand_core.RngCore R)
    (self : H) {Hash} (hhash : ByteHash_spec hashInst self Hash)
    (h : fill_bytes_spec inst) (rng : R) (message : U8) :
    commitment.commit hashInst inst self rng message
    ⦃ ((c, opening), _) =>
      commitment.verify hashInst self c opening
        ⦃ valid => valid = true ⦄ ⦄ := by
  step
  step*
  simp_all

end commitment.Spec

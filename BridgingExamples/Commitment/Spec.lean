import BridgingExamples.Commitment.Aeneas
import Common.Metadata

namespace commitment.Spec

open Aeneas Aeneas.Std BridgingExamples

/-- `fill_bytes(rng, buffer)` succeeds and returns `(rng1, filled)` with `|filled| = |buffer|`. The
relation `Fill(rng, filled, rng1)` holds for the state, the returned bytes and the new state. -/
@[assumption_for rand_core.RngCore.fill_bytes]
def fill_bytes_spec {R : Type} (inst : rand_core.RngCore R) (Fill : R → List U8 → R → Prop) :
    Prop :=
  ∀ rng buffer,
    inst.fill_bytes rng buffer
    ⦃ (rng1, filled) => filled.length = buffer.length ∧ Fill rng filled rng1 ⦄

/-- `hash` computes the function `Hash`. -/
@[assumption_for ByteHash]
def ByteHash_spec {H : Type} (hashInst : ByteHash H) (self : H) (Hash : U8 → U8 → U8) : Prop :=
  ∀ message salt,
    hashInst.hash self message salt ⦃ c => c = Hash message salt ⦄

/-- `commit(rng, message)` returns `((c, (message, salt)), rng1)` with `Fill(rng, [salt], rng1)` and
`c = Hash(message, salt)`. -/
@[step, spec_for commitment.commit]
theorem commit_spec {H R : Type} (hashInst : ByteHash H) (inst : rand_core.RngCore R)
    (self : H) {Hash} (hhash : ByteHash_spec hashInst self Hash)
    {Fill} (h : fill_bytes_spec inst Fill) (rng : R) (message : U8) :
    commitment.commit hashInst inst self rng message
    ⦃ ((c, opening), rng1) =>
      Fill rng [opening.salt] rng1 ∧
      opening.message = message ∧ c = Hash message opening.salt ⦄ := by
  unfold fill_bytes_spec at h
  unfold ByteHash_spec at hhash
  unfold commitment.commit
  step*
  obtain ⟨_, hs1⟩ := List.length_eq_one_iff.mp (show s1.val.length = 1 by scalar_tac)
  simp_all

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
    {Fill} (h : fill_bytes_spec inst Fill) (rng : R) (message : U8) :
    commitment.commit hashInst inst self rng message
    ⦃ ((c, opening), _) =>
      commitment.verify hashInst self c opening
        ⦃ valid => valid = true ⦄ ⦄ := by
  step
  step*
  simp_all

end commitment.Spec

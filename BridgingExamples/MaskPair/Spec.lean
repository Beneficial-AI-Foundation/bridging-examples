import BridgingExamples.MaskPair.Aeneas
import Common.Metadata

namespace mask_pair.Spec

open Aeneas Aeneas.Std BridgingExamples

/-- `fill_bytes(rng, buffer)` succeeds and returns `(rng1, filled)` with `|filled| = |buffer|`. The
relation `Fill(rng, filled, rng1)` holds for the state, the returned bytes and the new state. -/
@[assumption_for rand_core.RngCore.fill_bytes]
def fill_bytes_spec {R : Type} (inst : rand_core.RngCore R) (Fill : R → List U8 → R → Prop) :
    Prop :=
  ∀ rng buffer,
    inst.fill_bytes rng buffer
    ⦃ (rng1, filled) => filled.length = buffer.length ∧ Fill rng filled rng1 ⦄

/-- `mask(rng, v)` returns `((pad, v ⊕ pad), rng1)` with `Fill(rng, [pad], rng1)`. -/
@[step, spec_for mask_pair.mask]
theorem mask_spec {R : Type} (inst : rand_core.RngCore R)
    {Fill} (h : fill_bytes_spec inst Fill)
    (rng : R) (v : U8) :
    mask_pair.mask inst rng v
    ⦃ ((pad, masked), rng1) => Fill rng [pad] rng1 ∧ masked = v ^^^ pad ⦄ := by
  unfold fill_bytes_spec at h
  unfold mask_pair.mask
  step*
  obtain ⟨_, hs1⟩ := List.length_eq_one_iff.mp (show s1.val.length = 1 by scalar_tac)
  exact ⟨by simp_all, by scalar_tac⟩

/-- `mask_pair(rng, v1, v2)` returns `(((pad1, masked1), (pad2, masked2)), rng2)` with
`masked1 = v1 ⊕ pad1` and `masked2 = (v2 ⊕ masked1) ⊕ pad2`. For some state `rng1`,
`Fill(rng, [pad1], rng1)` and `Fill(rng1, [pad2], rng2)`. -/
@[step, spec_for mask_pair.mask_pair]
theorem mask_pair_spec {R : Type} (inst : rand_core.RngCore R)
    {Fill} (h : fill_bytes_spec inst Fill)
    (rng : R) (v1 v2 : U8) :
    mask_pair.mask_pair inst rng v1 v2
    ⦃ (((pad1, masked1), (pad2, masked2)), rng2) =>
      (∃ rng1, Fill rng [pad1] rng1 ∧ Fill rng1 [pad2] rng2) ∧
      masked1 = v1 ^^^ pad1 ∧ masked2 = (v2 ^^^ masked1) ^^^ pad2 ⦄ := by
  unfold mask_pair.mask_pair
  step*

end mask_pair.Spec

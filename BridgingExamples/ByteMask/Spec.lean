import BridgingExamples.ByteMask.Aeneas
import Common.Metadata

namespace byte_mask.Spec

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
@[step, spec_for byte_mask.mask]
theorem mask_spec {R : Type} (inst : rand_core.RngCore R)
    {Fill} (h : fill_bytes_spec inst Fill)
    (rng : R) (v : U8) :
    byte_mask.mask inst rng v
    ⦃ ((pad, masked), rng1) => Fill rng [pad] rng1 ∧ masked = v ^^^ pad ⦄ := by
  unfold fill_bytes_spec at h
  unfold byte_mask.mask
  step*
  obtain ⟨_, hs1⟩ := List.length_eq_one_iff.mp (show s1.val.length = 1 by scalar_tac)
  exact ⟨by simp_all, by scalar_tac⟩

/-- `unmask(pad, masked) = masked ⊕ pad`. -/
@[step, spec_for unmask]
theorem unmask_spec (pad masked : U8) : unmask pad masked ⦃ r => r = masked ^^^ pad ⦄ := by
  simp [unmask]

/-- `unmask(mask(v)) = v`. -/
@[spec_for byte_mask.mask unmask]
theorem mask_unmask {R : Type} (inst : rand_core.RngCore R)
    {Fill} (h : fill_bytes_spec inst Fill)
    (rng : R) (v : U8) :
    byte_mask.mask inst rng v
    ⦃ ((pad, masked), _) =>
      unmask pad masked
        ⦃ r => r = v ⦄ ⦄ := by
  step
  step*
  apply UScalar.eq_of_val_eq
  simp [*]

end byte_mask.Spec

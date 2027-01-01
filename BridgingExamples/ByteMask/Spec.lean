import BridgingExamples.ByteMask.Aeneas
import Common.Metadata

namespace byte_mask.Spec

open Aeneas Aeneas.Std BridgingExamples

/-- `fill_bytes` succeeds and returns a buffer of the same length as the buffer it is given. -/
@[assumption_for rand_core.RngCore.fill_bytes]
def fill_bytes_spec {R : Type} (inst : rand_core.RngCore R) : Prop :=
  ∀ rng buffer,
    inst.fill_bytes rng buffer ⦃ (_, filled) => filled.length = buffer.length ⦄

/-- `mask(v)` returns `(pad, v ⊕ pad)`. -/
@[step, spec_for byte_mask.mask]
theorem mask_spec {R : Type} (inst : rand_core.RngCore R)
    (h : fill_bytes_spec inst)
    (rng : R) (v : U8) :
    byte_mask.mask inst rng v ⦃ ((pad, masked), _) => masked = v ^^^ pad ⦄ := by
  unfold fill_bytes_spec at h
  unfold byte_mask.mask
  step*

/-- `unmask(pad, masked) = masked ⊕ pad`. -/
@[step, spec_for unmask]
theorem unmask_spec (pad masked : U8) : unmask pad masked ⦃ r => r = masked ^^^ pad ⦄ := by
  simp [unmask]

/-- `unmask(mask(v)) = v`. -/
@[spec_for byte_mask.mask unmask]
theorem mask_unmask {R : Type} (inst : rand_core.RngCore R)
    (h : fill_bytes_spec inst)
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

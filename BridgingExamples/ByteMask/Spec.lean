import BridgingExamples.ByteMask.Aeneas
import Common.Result
import Common.Metadata
import Common.Oracle.Buffers

namespace byte_mask.Spec

open Aeneas Aeneas.Std BridgingExamples BridgingExamples.Oracle

/-- `fill_bytes` succeeds and returns a buffer of the same length as the buffer it is given. -/
@[assumption_for rand_core.RngCore.fill_bytes]
def fill_bytes_spec {R : Type} (inst : rand_core.RngCore R) : Prop :=
  ∀ rng buffer,
    inst.fill_bytes rng buffer ⦃ (_, filled) => filled.length = buffer.length ⦄

/-- `mask` returns a pad and the value masked with it. -/
@[step, spec_for byte_mask.mask]
theorem mask_spec {R : Type} (inst : rand_core.RngCore R)
    (h : fill_bytes_spec inst)
    (rng : R) (v : U8) :
    byte_mask.mask inst rng v ⦃ ((pad, masked), _) => masked = v ^^^ pad ⦄ := by
  unfold fill_bytes_spec at h
  unfold byte_mask.mask
  step*

/-- The spec program of `mask`:

    mask(rng, v) =
      (rng1, filled) ← fill_bytes(rng, 1)
      pad := if |filled| = 1 then filled else [0; 1]
      return ((pad[0], v ⊕ pad[0]), rng1)
-/
def mask {R : Type} (inst : rand_core.RngCore R) (rng : R) (v : U8) : Result ((U8 × U8) × R) := do
  let (rng1, filled) ← inst.fill_bytes rng (zeros 1#usize)
  let pad := Array.from_slice (Array.repeat 1#usize 0#u8) filled
  pure ((pad.val[0]!, v ^^^ pad.val[0]!), rng1)

/-- `mask` returns the same result as `Spec.mask`. -/
@[spec_for byte_mask.mask]
theorem mask_eq {R : Type} (inst : rand_core.RngCore R) (rng : R) (v : U8) :
    byte_mask.mask inst rng v = Spec.mask inst rng v := by
  simp [byte_mask.mask, Spec.mask, lift, Array.to_slice_mut, uncurry_eq, zeros, pure_tc_eq,
    Array.index_usize]

/-- `unmask` removes the pad from the masked byte. -/
@[step, spec_for unmask]
theorem unmask_spec (pad masked : U8) : unmask pad masked ⦃ r => r = masked ^^^ pad ⦄ := by
  simp [unmask]

/-- `unmask` recovers the value that `mask` masked. -/
@[spec_for byte_mask.mask unmask]
theorem mask_unmask {R : Type} (inst : rand_core.RngCore R)
    (h : fill_bytes_spec inst)
    (rng : R) (v : U8) :
    (do
      let ((pad, masked), _) ← byte_mask.mask inst rng v
      unmask pad masked)
    ⦃ r => r = v ⦄ := by
  step*
  apply UScalar.eq_of_val_eq
  simp [*]

end byte_mask.Spec

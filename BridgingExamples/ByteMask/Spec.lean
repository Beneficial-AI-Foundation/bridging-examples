import BridgingExamples.ByteMask.Aeneas
import Common.Result
import Common.Metadata
import Common.Oracle.Buffers

namespace byte_mask.Spec

open Aeneas Aeneas.Std BridgingExamples BridgingExamples.Oracle

/-- If `fill_bytes` succeeds, the buffer it returns has the same length as the buffer it is
given. -/
@[assumption_for rand_core.RngCore.fill_bytes]
def fill_bytes_spec {R : Type} (inst : rand_core.RngCore R) : Prop :=
  ∀ rng buffer rng1 filled,
    inst.fill_bytes rng buffer = .ok (rng1, filled) →
      filled.length = buffer.length

/-- The spec program of `mask`:

    mask(rng, v) =
      (rng1, pad) ← fill_bytes(rng, 1)
      return ((pad[0], v ⊕ pad[0]), rng1)
-/
def mask {R : Type} (inst : rand_core.RngCore R) (rng : R) (v : U8) : Result ((U8 × U8) × R) := do
  let (rng1, pad) ← inst.fill_bytes rng (zeros 1#usize)
  pure ((pad.val[0]!, v ^^^ pad.val[0]!), rng1)

/-- `mask` returns the same result as `Spec.mask`. -/
@[spec_for byte_mask.mask]
theorem mask_spec {R : Type} (inst : rand_core.RngCore R)
    (h : fill_bytes_spec inst)
    (rng : R) (v : U8) :
    byte_mask.mask inst rng v = Spec.mask inst rng v := by
  simp only [byte_mask.mask, Spec.mask, lift, Array.to_slice_mut, Aeneas.Std.bind_ok, uncurry_eq,
    zeros, pure_tc_eq]
  refine bind_congr_ok _ fun ⟨rng1, filled⟩ hfill => ?_
  have hlen : filled.val.length = 1 := by simpa using h _ _ _ _ hfill
  obtain ⟨byte, hbyte⟩ := List.length_eq_one_iff.mp hlen
  simp [Array.from_slice, Array.index_usize, hbyte]

/-- `unmask` removes the pad from the masked byte. -/
@[step, spec_for unmask]
theorem unmask_spec (pad masked : U8) : unmask pad masked ⦃ r => r = masked ^^^ pad ⦄ := by
  simp [unmask]

/-- Unmasking with the pad gives back the value. -/
@[spec_for unmask]
theorem unmask_mask (pad v : U8) : unmask pad (v ^^^ pad) = Result.ok v := by
  simp only [unmask]
  congr 1
  apply UScalar.eq_of_val_eq
  simp

end byte_mask.Spec

import BridgingExamples.MaskPair.Aeneas
import Common.Result
import Common.Metadata
import Common.Oracle.Buffers

namespace mask_pair.Spec

open Aeneas Aeneas.Std BridgingExamples BridgingExamples.Oracle

/-- `fill_bytes` returns a buffer of the same length as the buffer it is given. -/
@[assumption_for rand_core.RngCore.fill_bytes]
def fill_bytes_spec {R : Type} (inst : rand_core.RngCore R) : Prop :=
  ∀ rng buffer rng1 filled,
    inst.fill_bytes rng buffer = .ok (rng1, filled) →
      filled.length = buffer.length

/-- The program of `mask`:

    mask(rng, v) =
      (rng1, pad) ← fill_bytes(rng, 1)
      return ((pad, v ⊕ pad), rng1)
-/
def mask {R : Type} (inst : rand_core.RngCore R) (rng : R) (v : U8) : Result ((U8 × U8) × R) := do
  let (rng1, pad) ← inst.fill_bytes rng (zeros 1#usize)
  pure ((pad.val[0]!, v ^^^ pad.val[0]!), rng1)

/-- `mask` returns the same result as `Spec.mask`. -/
@[spec_for mask_pair.mask]
theorem mask_spec {R : Type} (inst : rand_core.RngCore R)
    (h : fill_bytes_spec inst)
    (rng : R) (v : U8) :
    mask_pair.mask inst rng v = Spec.mask inst rng v := by
  simp only [mask_pair.mask, Spec.mask, lift, Array.to_slice_mut, Aeneas.Std.bind_ok, uncurry_eq,
    zeros, pure_tc_eq]
  refine bind_congr_ok _ fun ⟨rng1, filled⟩ hfill => ?_
  have hlen : filled.val.length = 1 := by simpa using h _ _ _ _ hfill
  obtain ⟨byte, hbyte⟩ := List.length_eq_one_iff.mp hlen
  simp [Array.from_slice, Array.index_usize, hbyte]

-- The crate and the function have the same name, `mask_pair`.
set_option linter.dupNamespace false in
/-- The program of `mask_pair`:

    mask_pair(rng, v1, v2) =
      ((pad1, masked1), rng1) ← mask(rng, v1)
      ((pad2, masked2), rng2) ← mask(rng1, v2 ⊕ masked1)
      return (((pad1, masked1), (pad2, masked2)), rng2)
-/
def mask_pair {R : Type} (inst : rand_core.RngCore R) (rng : R) (v1 v2 : U8) :
    Result (((U8 × U8) × (U8 × U8)) × R) := do
  let ((pad1, masked1), rng1) ← Spec.mask inst rng v1
  let ((pad2, masked2), rng2) ← Spec.mask inst rng1 (v2 ^^^ masked1)
  pure (((pad1, masked1), (pad2, masked2)), rng2)

/-- `mask_pair` returns the same result as `Spec.mask_pair`. -/
@[spec_for mask_pair.mask_pair]
theorem mask_pair_spec {R : Type} (inst : rand_core.RngCore R)
    (h : fill_bytes_spec inst)
    (rng : R) (v1 v2 : U8) :
    mask_pair.mask_pair inst rng v1 v2 = Spec.mask_pair inst rng v1 v2 := by
  simp only [mask_pair.mask_pair, Spec.mask_pair, mask_spec inst h, lift, Aeneas.Std.bind_ok,
    uncurry_eq, pure_tc_eq]

end mask_pair.Spec

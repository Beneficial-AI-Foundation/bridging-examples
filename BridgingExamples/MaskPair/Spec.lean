import BridgingExamples.MaskPair.Aeneas
import Common.Result
import Common.Metadata
import Common.Oracle.Buffers

set_option linter.dupNamespace false

namespace mask_pair.Spec

open Aeneas Aeneas.Std BridgingExamples BridgingExamples.Oracle

/-- `fill_bytes` succeeds and returns a buffer of the same length as the buffer it is given. -/
@[assumption_for rand_core.RngCore.fill_bytes]
def fill_bytes_spec {R : Type} (inst : rand_core.RngCore R) : Prop :=
  ∀ rng buffer,
    inst.fill_bytes rng buffer ⦃ (_, filled) => filled.length = buffer.length ⦄

/-- `mask` returns a pad and the value masked with it. -/
@[step, spec_for mask_pair.mask]
theorem mask_spec {R : Type} (inst : rand_core.RngCore R)
    (h : fill_bytes_spec inst)
    (rng : R) (v : U8) :
    mask_pair.mask inst rng v ⦃ ((pad, masked), _) => masked = v ^^^ pad ⦄ := by
  unfold fill_bytes_spec at h
  unfold mask_pair.mask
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
@[spec_for mask_pair.mask]
theorem mask_eq {R : Type} (inst : rand_core.RngCore R) (rng : R) (v : U8) :
    mask_pair.mask inst rng v = Spec.mask inst rng v := by
  simp [mask_pair.mask, Spec.mask, lift, Array.to_slice_mut, uncurry_eq, zeros, pure_tc_eq,
    Array.index_usize]

/-- `mask_pair` returns two pads and two masked bytes: the first masks `v1`, the second masks `v2`
combined by XOR with the first masked byte. -/
@[step, spec_for mask_pair.mask_pair]
theorem mask_pair_spec {R : Type} (inst : rand_core.RngCore R)
    (h : fill_bytes_spec inst)
    (rng : R) (v1 v2 : U8) :
    mask_pair.mask_pair inst rng v1 v2 ⦃ (((pad1, masked1), (pad2, masked2)), _) =>
      masked1 = v1 ^^^ pad1 ∧ masked2 = (v2 ^^^ masked1) ^^^ pad2 ⦄ := by
  unfold mask_pair.mask_pair
  step*

/-- The spec program of `mask_pair`:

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
theorem mask_pair_eq {R : Type} (inst : rand_core.RngCore R) (rng : R) (v1 v2 : U8) :
    mask_pair.mask_pair inst rng v1 v2 = Spec.mask_pair inst rng v1 v2 := by
  simp only [mask_pair.mask_pair, Spec.mask_pair, mask_eq, lift, Aeneas.Std.bind_ok, uncurry_eq,
    pure_tc_eq]

end mask_pair.Spec

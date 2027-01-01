import BridgingExamples.MaskPair.Aeneas
import Common.Metadata

namespace mask_pair.Spec

open Aeneas Aeneas.Std BridgingExamples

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

/-- `mask_pair` returns two pads and two masked bytes: the first masks `v1`, the second masks `v2`
combined by XOR with the first masked byte. -/
@[step, spec_for mask_pair.mask_pair]
theorem mask_pair_spec {R : Type} (inst : rand_core.RngCore R)
    (h : fill_bytes_spec inst)
    (rng : R) (v1 v2 : U8) :
    mask_pair.mask_pair inst rng v1 v2
    ⦃ (((pad1, masked1), (pad2, masked2)), _) =>
      masked1 = v1 ^^^ pad1 ∧ masked2 = (v2 ^^^ masked1) ^^^ pad2 ⦄ := by
  unfold mask_pair.mask_pair
  step*

end mask_pair.Spec

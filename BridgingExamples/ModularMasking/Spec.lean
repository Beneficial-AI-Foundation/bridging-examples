import BridgingExamples.ModularMasking.Aeneas
import Common.Metadata

namespace modular_masking.Spec

open Aeneas Aeneas.Std BridgingExamples

/-- For `q > 0`, `sample_range(q)` succeeds and returns some `pad < q`. -/
@[assumption_for sample_range]
def sample_range_spec {R : Type} (inst : rand_core.RngCore R) : Prop :=
  ∀ (rng : R) (q : U32), 0 < q.val →
    sample_range inst rng q ⦃ (pad, _) => pad.val < q.val ⦄

/-- For `q > 0`, `random_field(q)` returns some `pad < q`. -/
@[step, spec_for modular_masking.random_field]
theorem random_field_spec {R : Type} (inst : rand_core.RngCore R)
    (h : sample_range_spec inst)
    (rng : R) (q : U32) (hq : 0 < q.val) :
    modular_masking.random_field inst rng q ⦃ (pad, _) => pad.val < q.val ⦄ := by
  unfold sample_range_spec at h
  unfold modular_masking.random_field
  step*

/-- For `q > 0`, `field_mask(q, value, pad) = (value + pad) mod q`. -/
@[step, spec_for field_mask]
theorem field_mask_spec (q value pad : U32) (hq : 0 < q.val) :
    field_mask q value pad ⦃ r => r.val = (value.val + pad.val) % q.val ⦄ := by
  unfold field_mask
  step*

/-- For `q > 0`, `random_mask(q, value)` returns `(value + pad) mod q` for some `pad < q`. -/
@[step, spec_for modular_masking.random_mask]
theorem random_mask_spec {R : Type} (inst : rand_core.RngCore R)
    (h : sample_range_spec inst)
    (rng : R) (q value : U32) (hq : 0 < q.val) :
    modular_masking.random_mask inst rng q value
    ⦃ (masked, _) =>
      ∃ pad : U32, pad.val < q.val ∧ masked.val = (value.val + pad.val) % q.val ⦄ := by
  unfold modular_masking.random_mask
  step*
  exact ⟨pad, pad_post, i_post⟩

end modular_masking.Spec

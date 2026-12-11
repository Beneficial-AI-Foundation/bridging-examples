import BridgingExamples.ModularMasking.Aeneas
import Common.Result
import Common.Metadata

namespace modular_masking.Spec

open Aeneas Aeneas.Std BridgingExamples

/-- Sample a residue modulo `q` with one `sample_range` call. -/
noncomputable def random_field {R : Type} (inst : rand_core.RngCore R) (rng : R) (q : U32) :
    Result (U32 × R) :=
  sample_range inst rng q

/-- `random_field` returns the same result as `Spec.random_field`. -/
@[spec_for modular_masking.random_field]
theorem random_field_spec {R : Type} (inst : rand_core.RngCore R) (rng : R) (q : U32) :
    modular_masking.random_field inst rng q = Spec.random_field inst rng q := rfl

/-- `field_mask` adds `value` and `pad` modulo `q`. -/
@[step, spec_for field_mask]
theorem field_mask_spec (q value pad : U32) (hq : 0 < q.val) :
    field_mask q value pad ⦃ r => r.val = (value.val + pad.val) % q.val ⦄ := by
  unfold field_mask
  step*

/-- Sample a pad modulo `q` with `Spec.random_field` and add it to `value` modulo `q`. -/
noncomputable def random_mask {R : Type} (inst : rand_core.RngCore R) (rng : R) (q value : U32) :
    Result (U32 × R) := do
  let (pad, rng1) ← Spec.random_field inst rng q
  let masked ← field_mask q value pad
  pure (masked, rng1)

/-- `random_mask` returns the same result as `Spec.random_mask`. -/
@[spec_for modular_masking.random_mask]
theorem random_mask_spec {R : Type} (inst : rand_core.RngCore R) (rng : R) (q value : U32) :
    modular_masking.random_mask inst rng q value = Spec.random_mask inst rng q value := rfl

end modular_masking.Spec

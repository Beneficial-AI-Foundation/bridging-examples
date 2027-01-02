import BridgingExamples.ModularMasking.Aeneas
import Common.Metadata

namespace modular_masking.Spec

open Aeneas Aeneas.Std BridgingExamples

/-- For `q > 0`, `sample_range(rng, q)` succeeds and returns `(pad, rng1)` with `pad < q`. The
relation `Sample(rng, q, pad, rng1)` holds for the state, `q`, the pad and the new state. -/
@[assumption_for sample_range]
def sample_range_spec {R : Type} (inst : rand_core.RngCore R) (Sample : R → U32 → U32 → R → Prop) :
    Prop :=
  ∀ (rng : R) (q : U32), 0 < q.val →
    sample_range inst rng q ⦃ (pad, rng1) => pad.val < q.val ∧ Sample rng q pad rng1 ⦄

/-- For `q > 0`, `random_field(rng, q)` returns `(pad, rng1)` with `pad < q` and
`Sample(rng, q, pad, rng1)`. -/
@[step, spec_for modular_masking.random_field]
theorem random_field_spec {R : Type} (inst : rand_core.RngCore R)
    {Sample} (h : sample_range_spec inst Sample)
    (rng : R) (q : U32) (hq : 0 < q.val) :
    modular_masking.random_field inst rng q
    ⦃ (pad, rng1) => pad.val < q.val ∧ Sample rng q pad rng1 ⦄ := by
  unfold sample_range_spec at h
  unfold modular_masking.random_field
  step*

/-- For `q > 0`, `field_mask(q, value, pad) = (value + pad) mod q`. -/
@[step, spec_for field_mask]
theorem field_mask_spec (q value pad : U32) (hq : 0 < q.val) :
    field_mask q value pad ⦃ r => r.val = (value.val + pad.val) % q.val ⦄ := by
  unfold field_mask
  step*

/-- For `q > 0`, `random_mask(rng, q, value)` returns `((value + pad) mod q, rng1)` for some
`pad < q` with `Sample(rng, q, pad, rng1)`. -/
@[step, spec_for modular_masking.random_mask]
theorem random_mask_spec {R : Type} (inst : rand_core.RngCore R)
    {Sample} (h : sample_range_spec inst Sample)
    (rng : R) (q value : U32) (hq : 0 < q.val) :
    modular_masking.random_mask inst rng q value
    ⦃ (masked, rng1) =>
      ∃ pad, pad.val < q.val ∧ Sample rng q pad rng1 ∧
        masked.val = (value.val + pad.val) % q.val ⦄ := by
  unfold modular_masking.random_mask
  step*

end modular_masking.Spec

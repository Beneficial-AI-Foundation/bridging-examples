import BridgingExamples.ModularMasking.Aeneas
import Common.Result
import Common.Metadata

namespace modular_masking.Spec

open Aeneas Aeneas.Std BridgingExamples

/-- `random_field` samples a residue modulo `q` with one `sample_range` call.

Postconditions:

    random_field(rng, q) = sample_range(rng, q)
-/
@[spec_for random_field]
theorem random_field_spec {R : Type} (inst : rand_core.RngCore R) (rng : R) (q : U32) :
    random_field inst rng q = sample_range inst rng q := rfl

/-- `field_mask` adds `value` and `pad` modulo `q`.

Preconditions:
* `hq`: `q > 0`.

Postconditions:

    field_mask(q, value, pad) = (value + pad) mod q
-/
@[step, spec_for field_mask]
theorem field_mask_spec (q value pad : U32) (hq : 0 < q.val) :
    field_mask q value pad ⦃ r => r.val = (value.val + pad.val) % q.val ⦄ := by
  unfold field_mask
  step*

/-- `random_mask` samples a pad modulo `q` with one `sample_range` call and adds it to `value`
modulo `q`.

Postconditions:

    random_mask(rng, q, value) =
      (pad, rng1) ← sample_range(rng, q)
      return (field_mask(q, value, pad), rng1)
-/
@[spec_for random_mask]
theorem random_mask_spec {R : Type} (inst : rand_core.RngCore R) (rng : R) (q value : U32) :
    random_mask inst rng q value =
    (do
      let (pad, rng1) ← sample_range inst rng q
      let masked ← field_mask q value pad
      pure (masked, rng1)) := rfl

end modular_masking.Spec

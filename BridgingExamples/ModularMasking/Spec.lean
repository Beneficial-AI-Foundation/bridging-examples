import BridgingExamples.ModularMasking.Aeneas
import Common.Result
import Common.Metadata

namespace modular_masking.Spec

open Aeneas Aeneas.Std BridgingExamples

/-- `sample_range` succeeds and returns a value below its bound `q > 0`. -/
@[assumption_for sample_range]
def sample_range_spec {R : Type} (inst : rand_core.RngCore R) : Prop :=
  ∀ (rng : R) (q : U32), 0 < q.val →
    sample_range inst rng q ⦃ (pad, _) => pad.val < q.val ⦄

/-- `random_field` returns a value below its bound `q > 0`. -/
@[step, spec_for modular_masking.random_field]
theorem random_field_spec {R : Type} (inst : rand_core.RngCore R)
    (h : sample_range_spec inst)
    (rng : R) (q : U32) (hq : 0 < q.val) :
    modular_masking.random_field inst rng q ⦃ (pad, _) => pad.val < q.val ⦄ := by
  unfold sample_range_spec at h
  unfold modular_masking.random_field
  step*

/-- The spec program of `random_field`:

    random_field(rng, q) =
      return sample_range(rng, q)
-/
noncomputable def random_field {R : Type} (inst : rand_core.RngCore R) (rng : R) (q : U32) :
    Result (U32 × R) :=
  sample_range inst rng q

/-- `random_field` returns the same result as `Spec.random_field`. -/
@[spec_for modular_masking.random_field]
theorem random_field_eq {R : Type} (inst : rand_core.RngCore R) (rng : R) (q : U32) :
    modular_masking.random_field inst rng q = Spec.random_field inst rng q := rfl

/-- `field_mask` adds `value` and `pad` modulo `q`. -/
@[step, spec_for field_mask]
theorem field_mask_spec (q value pad : U32) (hq : 0 < q.val) :
    field_mask q value pad ⦃ r => r.val = (value.val + pad.val) % q.val ⦄ := by
  unfold field_mask
  step*

/-- `random_mask` returns the sum of `value` and a pad below `q`, modulo `q`. -/
@[step, spec_for modular_masking.random_mask]
theorem random_mask_spec {R : Type} (inst : rand_core.RngCore R)
    (h : sample_range_spec inst)
    (rng : R) (q value : U32) (hq : 0 < q.val) :
    modular_masking.random_mask inst rng q value ⦃ (masked, _) =>
      ∃ pad : U32, pad.val < q.val ∧ masked.val = (value.val + pad.val) % q.val ⦄ := by
  unfold modular_masking.random_mask
  step*
  exact ⟨pad, pad_post, i_post⟩

/-- The spec program of `random_mask`:

    random_mask(rng, q, value) =
      (pad, rng1) ← random_field(rng, q)
      masked ← field_mask(q, value, pad)
      return (masked, rng1)
-/
noncomputable def random_mask {R : Type} (inst : rand_core.RngCore R) (rng : R) (q value : U32) :
    Result (U32 × R) := do
  let (pad, rng1) ← Spec.random_field inst rng q
  let masked ← field_mask q value pad
  pure (masked, rng1)

/-- `random_mask` returns the same result as `Spec.random_mask`. -/
@[spec_for modular_masking.random_mask]
theorem random_mask_eq {R : Type} (inst : rand_core.RngCore R) (rng : R) (q value : U32) :
    modular_masking.random_mask inst rng q value = Spec.random_mask inst rng q value := rfl

end modular_masking.Spec

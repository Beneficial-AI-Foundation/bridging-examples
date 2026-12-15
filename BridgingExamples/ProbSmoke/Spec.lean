import BridgingExamples.ProbSmoke.Aeneas
import Common.Result
import Common.Metadata

namespace prob_smoke.Spec

open Aeneas Aeneas.Std BridgingExamples

/-- The spec program of `fill_random`:

    fill_random(rng, buffer) =
      return fill_bytes(rng, buffer)
-/
def fill_random {R : Type} (inst : rand_core.RngCore R) (rng : R) (buffer : Slice U8) :
    Result (R × Slice U8) :=
  inst.fill_bytes rng buffer

/-- `fill_random` returns the same result as `Spec.fill_random`. -/
@[spec_for prob_smoke.fill_random]
theorem fill_random_spec {R : Type} (inst : rand_core.RngCore R) (rng : R)
    (buffer : Slice U8) :
    prob_smoke.fill_random inst rng buffer = Spec.fill_random inst rng buffer :=
  rfl

end prob_smoke.Spec

import BridgingExamples.ProbSmoke.Aeneas
import Common.Result
import Common.Metadata

namespace prob_smoke.Spec

open Aeneas Aeneas.Std BridgingExamples

/-- The spec program of `fill_random`:

    fill_random(stateRng, buffer) =
      return fill_bytes(stateRng, buffer)
-/
def fill_random {R : Type} (rngCore : rand_core.RngCore R) (stateRng : R) (buffer : Slice U8) :
    Result (R × Slice U8) :=
  rngCore.fill_bytes stateRng buffer

/-- `fill_random` returns the same result as `Spec.fill_random`. -/
@[spec_for prob_smoke.fill_random]
theorem fill_random_spec {R : Type} (rngCore : rand_core.RngCore R) (stateRng : R)
    (buffer : Slice U8) :
    prob_smoke.fill_random rngCore stateRng buffer = Spec.fill_random rngCore stateRng buffer :=
  rfl

end prob_smoke.Spec

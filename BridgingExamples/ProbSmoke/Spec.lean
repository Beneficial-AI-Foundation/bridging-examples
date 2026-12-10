import BridgingExamples.ProbSmoke.Aeneas
import Common.Result
import Common.Metadata

namespace prob_smoke.Spec

open Aeneas Aeneas.Std BridgingExamples

/-- `fill_random` makes one `fill_bytes` call and returns its result. -/
@[spec_for fill_random]
theorem fill_random_spec {R : Type} (rngCore : rand_core.RngCore R) (stateRng : R)
    (buffer : Slice U8) :
    fill_random rngCore stateRng buffer = rngCore.fill_bytes stateRng buffer := rfl

end prob_smoke.Spec

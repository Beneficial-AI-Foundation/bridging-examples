import BridgingExamples.ProbSmoke.Aeneas
import Common.Metadata

namespace prob_smoke.Spec

open Aeneas Aeneas.Std BridgingExamples

/-- `fill_bytes` succeeds and returns a buffer of the same length as the buffer it is given. -/
@[assumption_for rand_core.RngCore.fill_bytes]
def fill_bytes_spec {R : Type} (inst : rand_core.RngCore R) : Prop :=
  ∀ rng buffer,
    inst.fill_bytes rng buffer ⦃ (_, filled) => filled.length = buffer.length ⦄

/-- `fill_random` returns a buffer of the same length as the buffer it is given. -/
@[step, spec_for prob_smoke.fill_random]
theorem fill_random_spec {R : Type} (inst : rand_core.RngCore R)
    (h : fill_bytes_spec inst)
    (rng : R) (buffer : Slice U8) :
    prob_smoke.fill_random inst rng buffer ⦃ (_, filled) => filled.length = buffer.length ⦄ := by
  unfold fill_bytes_spec at h
  unfold prob_smoke.fill_random
  step*

end prob_smoke.Spec

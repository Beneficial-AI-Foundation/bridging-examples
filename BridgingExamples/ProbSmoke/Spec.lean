import BridgingExamples.ProbSmoke.Aeneas
import Common.Metadata

namespace prob_smoke.Spec

open Aeneas Aeneas.Std BridgingExamples

/-- `fill_bytes(rng, buffer)` succeeds and returns `(rng1, filled)` with `|filled| = |buffer|`. The
relation `Fill(rng, filled, rng1)` holds for the state, the returned bytes and the new state. -/
@[assumption_for rand_core.RngCore.fill_bytes]
def fill_bytes_spec {R : Type} (inst : rand_core.RngCore R) (Fill : R → List U8 → R → Prop) :
    Prop :=
  ∀ rng buffer,
    inst.fill_bytes rng buffer
    ⦃ (rng1, filled) => filled.length = buffer.length ∧ Fill rng filled rng1 ⦄

/-- `fill_random(rng, buffer)` returns `(rng1, filled)` with `|filled| = |buffer|` and
`Fill(rng, filled, rng1)`. -/
@[step, spec_for prob_smoke.fill_random]
theorem fill_random_spec {R : Type} (inst : rand_core.RngCore R)
    {Fill} (h : fill_bytes_spec inst Fill)
    (rng : R) (buffer : Slice U8) :
    prob_smoke.fill_random inst rng buffer
    ⦃ (rng1, filled) => filled.length = buffer.length ∧ Fill rng filled rng1 ⦄ := by
  unfold fill_bytes_spec at h
  unfold prob_smoke.fill_random
  step*

end prob_smoke.Spec

import BridgingExamples.ProbSmoke.Spec
import BridgingExamples.ProbSmoke.Oracle.Crypto
import BridgingExamples.ProbSmoke.Oracle.Helpers
import Common.Correspondence
import Common.Metadata
import Common.Oracle.Buffers

/-! Randomness as the initial generator state, from which `fill_bytes` returns uniform bytes. -/

namespace prob_smoke.Oracle.Bridge

open Aeneas Aeneas.Std BridgingExamples BridgingExamples.Oracle

/-- If `totalBytes(buffers) ≤ n`, then for `rng ← initial`, `fillBytes(rng, buffers)` has the
distribution of `Crypto.fillBytes(buffers)`. -/
@[assumption_for rand_core.RngCore.fill_bytes]
def fill_bytes_bridge {R : Type} (inst : rand_core.RngCore R) (initial : ProbComp R)
    (n : ℕ) : Prop :=
  ∀ buffers, totalBytes buffers ≤ n →
    (do
      let rng ← initial
      pure (fillBytes inst rng buffers))
    =ᵈ
    (do
      let filled ← Crypto.fillBytes buffers
      pure (Result.ok filled))

/-- For `rng ← initial`, the bytes that `fill_random(rng, buffer)` returns have the distribution of
`Crypto.fill_random(|buffer|)`. -/
theorem fill_random_bridge {R : Type} (inst : rand_core.RngCore R) (initial : ProbComp R)
    (buffer : Slice U8)
    (hbridge : fill_bytes_bridge inst initial buffer.length) :
    (do
      let rng ← initial
      pure (do
        let (_, bytes) ← fill_random inst rng buffer
        pure bytes))
    =ᵈ
    (do
      let bytes ← Crypto.fill_random buffer.length
      pure (Result.ok (sliceOfVector buffer bytes))) := by
  -- The pattern keeps the result of `fill_random` without the final state.
  show (do let rng ← initial; pure (Prod.snd <$> fill_random inst rng buffer)) =ᵈ _
  -- Without the final state, `fill_random` returns the one buffer that `fillBytes` fills.
  have hfactor : ∀ rng, Prod.snd <$> fill_random inst rng buffer =
      (fun filled : List (Slice U8) => filled[0]!) <$>
        fillBytes inst rng [buffer] := by
    intro rng
    simp only [Spec.fill_random_spec, Spec.fill_random, fillBytes, resultMap_eq_bind, uncurry_eq,
      pure_tc_eq, Aeneas.Std.bind_assoc, Aeneas.Std.bind_ok, List.getElem!_cons_zero]
  simp only [hfactor]
  -- The assumption replaces the filled buffer by uniform bytes.
  refine (map_call (hbridge [buffer] (by simp)) _).trans ?_
  simp only [Crypto.fillBytes, bind_assoc, pure_bind,
    List.getElem!_cons_zero, Crypto.fill_random, Crypto.fill_bytes]
  exact EvalDistEq.rfl

end prob_smoke.Oracle.Bridge

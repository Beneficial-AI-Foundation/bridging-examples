import BridgingExamples.ProbSmoke.Spec
import BridgingExamples.ProbSmoke.Entropy.Crypto
import Common.Correspondence
import Common.Metadata

/-! Randomness as entropy in the generator state. -/

namespace prob_smoke.Entropy.Bridge

open Aeneas Aeneas.Std BridgingExamples

/-- If `|buffer| ≤ n`, then for `rng ← states(n)`, `fill_bytes(rng, buffer)` has the
distribution of `Crypto.fill_bytes(|buffer|)` paired with a state `rng1 ← states(n - |buffer|)`. -/
@[assumption_for rand_core.RngCore.fill_bytes]
def fill_bytes_bridge {R : Type} (inst : rand_core.RngCore R) (states : ℕ → ProbComp R) :
    Prop :=
  ∀ (n : ℕ) (buffer : Slice U8), buffer.length ≤ n →
    (do
      let rng ← states n
      pure (inst.fill_bytes rng buffer))
    =ᵈ
    (do
      let bytes ← Crypto.fill_bytes buffer.length
      let rng1 ← states (n - buffer.length)
      pure (Result.ok (rng1, sliceOfVector buffer bytes)))

/-- For `rng ← states(n)`, `fill_random(rng, buffer)` has the distribution of
`Crypto.fill_random(|buffer|)` paired with a state `rng1 ← states(n - |buffer|)`. -/
theorem fill_random_bridge {R : Type} (inst : rand_core.RngCore R) (states : ℕ → ProbComp R)
    (hbridge : fill_bytes_bridge inst states)
    (buffer : Slice U8) (n : ℕ) (hn : buffer.length ≤ n) :
    (do
      let rng ← states n
      pure (prob_smoke.fill_random inst rng buffer))
    =ᵈ
    (do
      let bytes ← Crypto.fill_random buffer.length
      let rng1 ← states (n - buffer.length)
      pure (Result.ok (rng1, sliceOfVector buffer bytes))) := by
  simp only [Spec.fill_random_spec, Spec.fill_random, Crypto.fill_random]
  exact hbridge n buffer hn

end prob_smoke.Entropy.Bridge

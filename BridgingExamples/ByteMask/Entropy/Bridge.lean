import BridgingExamples.ByteMask.Spec
import BridgingExamples.ByteMask.Entropy.Crypto
import Common.Correspondence
import Common.Metadata

/-! Randomness as entropy in the generator state. -/

namespace byte_mask.Entropy.Bridge

open Aeneas Aeneas.Std BridgingExamples

/-- Let:
* `rngCore` be an implementation of the generator trait `rand_core.RngCore`, with state type `R`;
* `statesRng` be a family of distributions on `R`: `statesRng n` is the distribution of the
  generator state when `n` bytes can still be drawn.

Bridge assumption: for all `n` and every buffer of length `k ≤ n`, from a state drawn from
`statesRng n`, `rngCore.fill_bytes`
* fills the buffer with uniform bytes, as `Crypto.fill_bytes n` does;
* returns a state drawn from `statesRng n'`, independent of those bytes, where `n'` is the number
  that `Crypto.fill_bytes n` returns.

So a state drawn from `statesRng n` has at least `n` bytes of entropy. -/
@[assumption_for rand_core.RngCore.fill_bytes]
def fill_bytes_assumption {R : Type} (rngCore : rand_core.RngCore R)
    (statesRng : ℕ → ProbComp R) : Prop :=
  ∀ (n : ℕ) (buffer : Slice U8), buffer.length ≤ n →
    (do
      let stateRng ← statesRng n
      pure (rngCore.fill_bytes stateRng buffer))
    =ᵈ
    (do
      let (n', filled) ← Crypto.fill_bytes n buffer
      let stateRng ← statesRng n'
      pure (Result.ok (stateRng, filled)))

/-- Let:
* `rngCore` be an implementation of the generator trait `rand_core.RngCore`, with state type `R`;
* `statesRng` be a family of distributions on `R`: `statesRng n` is the distribution of the
  generator state when `n` bytes can still be drawn.

Bridge theorem: under the bridge assumption `fill_bytes_assumption rngCore statesRng`, for all
`n ≥ 1`, from a state drawn from `statesRng n`, `byte_mask.mask`
* returns a uniform pad and the value masked with it, as `Crypto.mask n` does;
* returns a state drawn from `statesRng n'`, independent of the pad, where `n'` is the number
  that `Crypto.mask n` returns. -/
theorem mask_bridge {R : Type} (rngCore : rand_core.RngCore R) (statesRng : ℕ → ProbComp R)
    (h : fill_bytes_assumption rngCore statesRng) (value : U8) (n : ℕ) (hn : 1 ≤ n) :
    (do
      let stateRng ← statesRng n
      pure (byte_mask.mask rngCore stateRng value))
    =ᵈ
    (do
      let (masked, n') ← Crypto.mask n value
      let stateRng ← statesRng n'
      pure (Result.ok (masked, stateRng))) := by
  simp only [Spec.mask_eq_map, Crypto.mask]
  -- `byte_mask.mask` needs one byte, the length of the buffer.
  refine (bind_call (h n Spec.padBuf hn) _).trans ?_
  simp only [Crypto.fill_bytes, bind_assoc, pure_bind, bind_tc_ok]
  -- The uniform bytes fill the one-byte buffer, so they are a single byte.
  refine EvalDistEq.bind_right _ fun (w : List.Vector U8 1) => ?_
  simp [Spec.maskOut, Spec.padOf, Spec.padBuf, sliceOfVector]

/-- `byte_mask.unmask pad masked` has the distribution of
`Result.ok <$> Crypto.unmask pad masked`. -/
theorem unmask_bridge (pad masked : U8) :
    (pure (byte_mask.unmask pad masked) : ProbComp _)
    =ᵈ
    (do
      let value ← Crypto.unmask pad masked
      pure (Result.ok value)) :=
  bridge_of_spec (Spec.unmask_spec pad masked)

end byte_mask.Entropy.Bridge

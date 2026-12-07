import BridgingExamples.MaskPair.Spec
import BridgingExamples.MaskPair.Entropy.Crypto
import Common.Correspondence
import Common.Metadata

/-! Randomness as entropy in the generator state. -/

namespace mask_pair.Entropy.Bridge

open Aeneas Aeneas.Std BridgingExamples mask_pair.Lemmas

/-- Let:
* `rngCore` be an implementation of the generator trait `rand_core.RngCore`, with state type `R`;
* `statesRng` be a family of distributions on `R`: `statesRng n` is the distribution of the
  generator state when `n` bytes can still be drawn.

Bridge assumption: for all `n` and every buffer of length `k ≤ n`, from a state drawn from
`statesRng n`, `rngCore.fill_bytes`
* fills the buffer with uniform bytes, as `Crypto.fill_bytes n` does;
* returns a state drawn from `statesRng n'`, independent of those bytes, where `n'` is the number
  that `Crypto.fill_bytes n` returns. -/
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

/-- Bridge theorem: under the bridge assumption `fill_bytes_assumption rngCore statesRng`, for all
`n ≥ 1`, from a state drawn from `statesRng n`, `mask_pair.mask`
* returns a uniform pad and the value masked with it, as `Crypto.mask n` does;
* returns a state drawn from `statesRng n'`, independent of the pad, where `n'` is the number
  that `Crypto.mask n` returns. -/
theorem mask_bridge {R : Type} (rngCore : rand_core.RngCore R) (statesRng : ℕ → ProbComp R)
    (h : fill_bytes_assumption rngCore statesRng) (value : U8) (n : ℕ) (hn : 1 ≤ n) :
    (do
      let stateRng ← statesRng n
      pure (mask_pair.mask rngCore stateRng value))
    =ᵈ
    (do
      let (masked, n') ← Crypto.mask n value
      let stateRng ← statesRng n'
      pure (Result.ok (masked, stateRng))) := by
  simp only [Spec.mask_eq_map, Spec.padBuf, Crypto.mask]
  -- `mask` needs one byte, the length of the buffer.
  refine (bind_call (h n _ (by rw [Array.length_to_slice]; exact hn)) _).trans ?_
  simp only [Crypto.fill_bytes, bind_assoc, pure_bind, bind_tc_ok]
  -- The uniform bytes are a vector of length 1.
  refine EvalDistEq.bind_right _ fun w => ?_
  simp [Spec.maskOut, Spec.padOf, sliceOfVector_val, show w.val.length = 1 from w.property]

/-- `Crypto.mask n` draws one byte: the number that it returns is `n - 1`. -/
theorem crypto_mask_count {n m : ℕ} {value : U8} {masked : U8 × U8}
    (h : (masked, m) ∈ support (Crypto.mask n value)) : m = n - 1 := by
  simp only [Crypto.mask, Crypto.fill_bytes, bind_assoc, pure_bind, mem_support_bind_iff,
    mem_support_pure_iff, Prod.mk.injEq] at h
  obtain ⟨_, _, _, h⟩ := h
  exact h

/-- Bridge theorem: under the bridge assumption, for all `n ≥ 2`, from a state drawn from
`statesRng n`, `mask_pair.mask_pair`
* returns what `Crypto.mask_pair n v1 v2` returns: two uniform pads and the two masked bytes;
* returns a state drawn from `statesRng n'`, independent of the two outputs, where `n'` is the
  number that `Crypto.mask_pair n` returns. -/
theorem mask_pair_bridge {R : Type} (rngCore : rand_core.RngCore R)
    (statesRng : ℕ → ProbComp R) (h : fill_bytes_assumption rngCore statesRng) (v1 v2 : U8)
    (n : ℕ) (hn : 2 ≤ n) :
    (do
      let stateRng ← statesRng n
      pure (mask_pair.mask_pair rngCore stateRng v1 v2))
    =ᵈ
    (do
      let (masked, n') ← Crypto.mask_pair n v1 v2
      let stateRng ← statesRng n'
      pure (Result.ok (masked, stateRng))) := by
  simp only [Spec.mask_pair_eq, Crypto.mask_pair, bind_assoc, pure_bind]
  exact bind_call_states statesRng n _ _ (mask_bridge rngCore statesRng h v1 n (by omega)) _ _
    fun masked m hm => mask_bridge rngCore statesRng h (v2 ^^^ masked.2) m
      (by rw [crypto_mask_count hm]; omega)

end mask_pair.Entropy.Bridge

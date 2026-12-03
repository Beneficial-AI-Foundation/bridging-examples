import BridgingExamples.ByteMask.Entropy.Spec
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
  refine (bind_call (h n _ (by rw [Array.length_to_slice]; exact hn)) _).trans ?_
  simp only [Crypto.fill_bytes, bind_assoc, pure_bind, bind_tc_ok]
  -- The uniform bytes fill the one-byte buffer, so they are a single byte.
  refine EvalDistEq.bind_right _ fun ⟨list, hlist⟩ => ?_
  rw [Array.length_to_slice] at hlist
  match list, hlist with
  | [byte], _ => simp [Spec.padOf, sliceOfVector]

/-- `Crypto.mask n` draws one byte: the number that it returns is `n - 1`. -/
theorem crypto_mask_count {n m : ℕ} {value : U8} {masked : U8 × U8}
    (h : (masked, m) ∈ support (Crypto.mask n value)) : m = n - 1 := by
  simp only [Crypto.mask, Crypto.fill_bytes, bind_assoc, pure_bind, mem_support_bind_iff,
    mem_support_pure_iff, Prod.mk.injEq] at h
  obtain ⟨_, _, _, h⟩ := h
  rw [h, Array.length_to_slice]
  rfl

/-- Two calls of `byte_mask.mask` on one generator: the second call starts from the state that the
first returns, and its value `value' masked` can depend on the output `masked` of the first.
Under the bridge assumption, for all `n ≥ 2`, from a state drawn from `statesRng n`, the two calls
* return what `Crypto.mask n value` followed by `Crypto.mask m (value' masked)` returns, where `m`
  is the number that the first call of `Crypto.mask` returns;
* return a state drawn from `statesRng m'`, independent of the two outputs, where `m'` is the
  number that the second call of `Crypto.mask` returns.

The proof chains `mask_bridge` twice with `bind_call_states`. -/
theorem mask_twice_bridge {R : Type} (rngCore : rand_core.RngCore R)
    (statesRng : ℕ → ProbComp R) (h : fill_bytes_assumption rngCore statesRng) (value : U8)
    (value' : U8 × U8 → U8) (n : ℕ) (hn : 2 ≤ n) :
    (do
      let stateRng ← statesRng n
      pure (byte_mask.mask rngCore stateRng value >>= fun q =>
        byte_mask.mask rngCore q.2 (value' q.1) >>= fun r => Result.ok ((q.1, r.1), r.2)))
    =ᵈ
    (do
      let (masked, m) ← Crypto.mask n value
      let (masked', m') ← Crypto.mask m (value' masked)
      let stateRng ← statesRng m'
      pure (Result.ok ((masked, masked'), stateRng))) :=
  bind_call_states statesRng n _ _ (mask_bridge rngCore statesRng h value n (by omega)) _ _
    fun masked m hm => mask_bridge rngCore statesRng h (value' masked) m
      (by rw [crypto_mask_count hm]; omega)

/-- Bridge theorem for the extracted `byte_mask.mask_pair`: under the bridge assumption, for all
`n ≥ 2`, from a state drawn from `statesRng n`, `mask_pair`
* returns what `Crypto.mask n v1` followed by `Crypto.mask m (v2 ^^^ masked.2)` returns, where `m`
  is the number that the first call of `Crypto.mask` returns;
* returns a state drawn from `statesRng m'`, independent of the two outputs, where `m'` is the
  number that the second call of `Crypto.mask` returns.

The proof rewrites `mask_pair` to two calls of `mask` (`Spec.mask_pair_eq`) and applies
`mask_twice_bridge`. -/
theorem mask_pair_bridge {R : Type} (rngCore : rand_core.RngCore R)
    (statesRng : ℕ → ProbComp R) (h : fill_bytes_assumption rngCore statesRng) (v1 v2 : U8)
    (n : ℕ) (hn : 2 ≤ n) :
    (do
      let stateRng ← statesRng n
      pure (byte_mask.mask_pair rngCore stateRng v1 v2))
    =ᵈ
    (do
      let (masked, m) ← Crypto.mask n v1
      let (masked', m') ← Crypto.mask m (v2 ^^^ masked.2)
      let stateRng ← statesRng m'
      pure (Result.ok ((masked, masked'), stateRng))) := by
  simp only [Spec.mask_pair_eq]
  exact mask_twice_bridge rngCore statesRng h v1 (fun y => v2 ^^^ y.2) n hn

/-- `byte_mask.unmask` returns what `Crypto.unmask` returns. -/
theorem unmask_bridge (pad masked : U8) :
    (pure (byte_mask.unmask pad masked) : ProbComp _)
    =ᵈ
    (do
      let value ← Crypto.unmask pad masked
      pure (Result.ok value)) :=
  bridge_of_spec (Spec.unmask_spec pad masked)

end byte_mask.Entropy.Bridge

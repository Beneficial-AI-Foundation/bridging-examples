import BridgingExamples.ByteMask.Spec
import BridgingExamples.ByteMask.Entropy.Crypto
import Common.Correspondence
import Common.Metadata
import Common.Oracle.Buffers

/-! Randomness as entropy in the generator state. -/

namespace byte_mask.Entropy.Bridge

open Aeneas Aeneas.Std BridgingExamples BridgingExamples.Oracle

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

/-- For `rng ← states(n)`, `mask(rng, v)` has the distribution of `Crypto.mask(v)` paired with a
state `rng1 ← states(n - 1)`. -/
theorem mask_bridge {R : Type} (inst : rand_core.RngCore R) (states : ℕ → ProbComp R)
    (hbridge : fill_bytes_bridge inst states)
    (v : U8) (n : ℕ) (hn : 1 ≤ n) :
    (do
      let rng ← states n
      pure (byte_mask.mask inst rng v))
    =ᵈ
    (do
      let (pad, masked) ← Crypto.mask v
      let rng1 ← states (n - 1)
      pure (Result.ok ((pad, masked), rng1))) := by
  -- `mask` is its `fill_bytes` call on a one-byte buffer, followed by the masking of `v`.
  have hmask : ∀ rng, byte_mask.mask inst rng v =
      inst.fill_bytes rng (zeros 1#usize) >>= fun (rng1, filled) =>
        let pad := Array.from_slice (Array.repeat 1#usize 0#u8) filled
        Result.ok ((pad.val[0]!, v ^^^ pad.val[0]!), rng1) := by
    intro rng
    simp [byte_mask.mask, lift, Array.to_slice_mut, Array.index_usize, zeros, uncurry_eq,
      bind_tc_eq]
  simp only [hmask]
  -- The assumption replaces the filled buffer by uniform bytes, and the next state by a state
  -- drawn from `states (n - 1)`.
  refine (bind_call (hbridge n (zeros 1#usize) (by simpa [zeros] using hn)) _).trans ?_
  simp only [Crypto.fill_bytes, Crypto.mask, bind_assoc, pure_bind, Aeneas.Std.bind_tc_ok,
    from_slice_sliceOfVector_val _ (zeros_length _)]
  have hlen : (zeros 1#usize).length = 1 := by simp [zeros]
  simp only [hlen]
  -- The one-byte buffer holds the one byte of `Crypto.fill_bytes`.
  exact uniformVector_one_bind (by simp [zeros]) fun pad => do
    let rng1 ← states (n - 1)
    pure (Result.ok ((pad, v ^^^ pad), rng1))

/-- `unmask` returns the same byte as `Crypto.unmask`. -/
theorem unmask_bridge (pad masked : U8) :
    (pure (byte_mask.unmask pad masked) : ProbComp _)
    =ᵈ
    (do
      let value ← Crypto.unmask pad masked
      pure (Result.ok value)) :=
  bridge_of_spec (Spec.unmask_spec pad masked)

end byte_mask.Entropy.Bridge

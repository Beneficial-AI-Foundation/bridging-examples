import BridgingExamples.ByteMask.Spec
import BridgingExamples.ByteMask.Oracle.Crypto
import BridgingExamples.ByteMask.Oracle.Helpers
import Common.Correspondence
import Common.Metadata
import Common.Oracle.Buffers

/-! Randomness as the initial generator state, from which `fill_bytes` returns uniform bytes. -/

namespace byte_mask.Oracle.Bridge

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

/-- For `rng ← initial`, the pad and the masked byte that `mask(rng, v)` returns have the
distribution of `Crypto.mask(v)`. -/
theorem mask_bridge {R : Type} (inst : rand_core.RngCore R) (initial : ProbComp R)
    (hbridge : fill_bytes_bridge inst initial 1)
    (v : U8) :
    (do
      let rng ← initial
      pure (do
        let ((pad, masked), _) ← mask inst rng v
        pure (pad, masked)))
    =ᵈ
    (do
      let y ← Crypto.mask v
      pure (Result.ok y)) := by
  -- The pattern keeps the result of `mask` without the final state.
  show (do let rng ← initial; pure (Prod.fst <$> mask inst rng v)) =ᵈ _
  -- Without the final state, `mask` is a function of the one buffer that `fillBytes` fills.
  have hfactor : ∀ rng, Prod.fst <$> mask inst rng v =
      (fun filled : List (Slice U8) =>
        let pad := Array.from_slice (Array.repeat 1#usize 0#u8) filled[0]!
        (pad.val[0]!, v ^^^ pad.val[0]!)) <$>
        fillBytes inst rng [zeros 1#usize] := by
    intro rng
    simp only [Spec.mask_eq, Spec.mask, fillBytes, resultMap_eq_bind,
      uncurry_eq, pure_tc_eq, Aeneas.Std.bind_assoc, Aeneas.Std.bind_ok,
      List.getElem!_cons_zero]
  simp only [hfactor]
  -- The assumption replaces the filled buffer by uniform bytes.
  refine (map_call (hbridge [zeros 1#usize] (by simp)) _).trans ?_
  simp only [Crypto.fillBytes, bind_assoc, pure_bind,
    Crypto.fill_bytes, List.getElem!_cons_zero,
    from_slice_sliceOfVector_val _ (zeros_length _), Crypto.mask]
  -- The one-byte buffer holds the one byte of `Crypto.fill_bytes`.
  exact uniformVector_one_bind (by simp) fun pad => pure (Result.ok (pad, v ^^^ pad))

/-- `unmask` returns the same byte as `Crypto.unmask`. -/
theorem unmask_bridge (pad masked : U8) :
    (pure (unmask pad masked) : ProbComp _)
    =ᵈ
    (do
      let r ← Crypto.unmask pad masked
      pure (Result.ok r)) :=
  bridge_of_spec (Spec.unmask_spec pad masked)

end byte_mask.Oracle.Bridge

import BridgingExamples.MaskPair.Spec
import BridgingExamples.MaskPair.Oracle.Crypto
import BridgingExamples.MaskPair.Oracle.Helpers
import Common.Correspondence
import Common.Metadata
import Common.Oracle.Buffers

/-! Randomness as the initial generator state, from which `fill_bytes` returns uniform bytes. -/

namespace mask_pair.Oracle.Bridge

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

/-- For `rng ← initial`, the pads and the masked bytes that `mask_pair(rng, v1, v2)` returns have
the distribution of `Crypto.mask_pair(v1, v2)`. -/
theorem mask_pair_bridge {R : Type} (inst : rand_core.RngCore R) (initial : ProbComp R)
    (hbridge : fill_bytes_bridge inst initial 2)
    (v1 v2 : U8) :
    (do
      let rng ← initial
      pure (do
        let (((pad1, masked1), (pad2, masked2)), _) ← mask_pair inst rng v1 v2
        pure ((pad1, masked1), (pad2, masked2))))
    =ᵈ
    (do
      let y ← Crypto.mask_pair v1 v2
      pure (Result.ok y)) := by
  -- The pattern keeps the result of `mask_pair` without the final state.
  show (do let rng ← initial; pure (Prod.fst <$> mask_pair inst rng v1 v2)) =ᵈ _
  -- Without the final state, `mask_pair` is a function of the two buffers that `fillBytes`
  -- fills.
  have hfactor : ∀ rng, Prod.fst <$> mask_pair inst rng v1 v2 =
      (fun filled : List (Slice U8) =>
        let pad1 := Array.from_slice (Array.repeat 1#usize 0#u8) filled[0]!
        let pad2 := Array.from_slice (Array.repeat 1#usize 0#u8) filled[1]!
        ((pad1.val[0]!, v1 ^^^ pad1.val[0]!),
          (pad2.val[0]!, (v2 ^^^ (v1 ^^^ pad1.val[0]!)) ^^^ pad2.val[0]!))) <$>
        fillBytes inst rng [zeros 1#usize, zeros 1#usize] := by
    intro rng
    simp only [Spec.mask_pair_eq, Spec.mask_pair, Spec.mask, fillBytes,
      resultMap_eq_bind, uncurry_eq, pure_tc_eq, Aeneas.Std.bind_assoc, Aeneas.Std.bind_ok,
      List.getElem!_cons_zero, List.getElem!_cons_succ]
  simp only [hfactor]
  -- The assumption replaces the two filled buffers by uniform bytes.
  refine (map_call (hbridge [zeros 1#usize, zeros 1#usize] (by simp)) _).trans ?_
  simp only [Crypto.fillBytes, bind_assoc, pure_bind,
    List.getElem!_cons_zero, List.getElem!_cons_succ,
    from_slice_sliceOfVector_val _ (zeros_length _), Crypto.mask_pair,
    Crypto.mask, Crypto.fill_bytes]
  -- The first one-byte buffer holds the one byte `pad1` of `Crypto.fill_bytes`, and so does the
  -- second.
  refine (uniformVector_one_bind (by simp) fun pad1 => do
    let bytes ← $ᵗ (List.Vector U8 (zeros 1#usize).length)
    pure (Result.ok ((pad1, v1 ^^^ pad1),
      (bytes.val[0]!, (v2 ^^^ (v1 ^^^ pad1)) ^^^ bytes.val[0]!)))).trans ?_
  refine EvalDistEq.bind_right _ fun pad1 => ?_
  exact uniformVector_one_bind (by simp) fun pad2 =>
    pure (Result.ok ((pad1[0], v1 ^^^ pad1[0]), (pad2, (v2 ^^^ (v1 ^^^ pad1[0])) ^^^ pad2)))

end mask_pair.Oracle.Bridge

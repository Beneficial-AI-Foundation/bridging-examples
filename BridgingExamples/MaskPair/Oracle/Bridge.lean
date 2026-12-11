import BridgingExamples.MaskPair.Spec
import BridgingExamples.MaskPair.Oracle.Crypto
import Common.Correspondence
import Common.Metadata
import Common.Oracle.Buffers

/-! Randomness as uniform bytes returned by `fill_bytes`. -/

namespace mask_pair.Oracle.Bridge

open Aeneas Aeneas.Std BridgingExamples BridgingExamples.Oracle

/-- Fill each buffer with the extracted `fill_bytes`, passing the state that each call returns to
the next call. -/
def fillBytes {R : Type} (inst : rand_core.RngCore R) :
    R → List (Slice U8) → Result (List (Slice U8))
  | _, [] => pure []
  | rng, buffer :: buffers => do
    let (rng1, bytes) ← inst.fill_bytes rng buffer
    let filled ← fillBytes inst rng1 buffers
    pure (bytes :: filled)

/-- Fill each buffer with `Crypto.fill_bytes`. -/
def Crypto.fillBytes : List (Slice U8) → ProbComp (List (Slice U8))
  | [] => pure []
  | buffer :: buffers => do
    let bytes ← Crypto.fill_bytes buffer.length
    let filled ← Crypto.fillBytes buffers
    pure (sliceOfVector buffer bytes :: filled)

/-- If `totalBytes(buffers) ≤ n`, then for `rng ← seed`, `fillBytes(rng, buffers)` has the
distribution of `Crypto.fillBytes(buffers)`. -/
@[assumption_for rand_core.RngCore.fill_bytes]
def fill_bytes_bridge {R : Type} (inst : rand_core.RngCore R) (seed : ProbComp R)
    (n : ℕ) : Prop :=
  ∀ buffers, totalBytes buffers ≤ n →
    (do
      let rng ← seed
      pure (fillBytes inst rng buffers))
    =ᵈ
    (do
      let filled ← Crypto.fillBytes buffers
      pure (Result.ok filled))

/-- For `rng ← seed`, the pad and the masked byte that `mask(rng, v)` returns have the
distribution of `Crypto.mask(v)`. -/
theorem mask_bridge {R : Type} (inst : rand_core.RngCore R) (seed : ProbComp R)
    (hspec : Spec.fill_bytes_spec inst)
    (hbridge : fill_bytes_bridge inst seed 1)
    (v : U8) :
    (do
      let rng ← seed
      pure (Prod.fst <$> mask inst rng v))
    =ᵈ
    (do
      let y ← Crypto.mask v
      pure (Result.ok y)) := by
  -- Without the final state, `mask` is a function of the one buffer that `fillBytes` fills.
  have hfactor : ∀ rng, Prod.fst <$> mask inst rng v =
      (fun filled : List (Slice U8) => (filled[0]!.val[0]!, v ^^^ filled[0]!.val[0]!)) <$>
        fillBytes inst rng [zeros 1#usize] := by
    intro rng
    simp only [Spec.mask_spec inst hspec, Spec.mask, fillBytes, resultMap_eq_bind,
      uncurry_eq, pure_tc_eq, Aeneas.Std.bind_assoc, Aeneas.Std.bind_ok,
      List.getElem!_cons_zero]
  simp only [hfactor]
  -- The assumption replaces the filled buffer by uniform bytes.
  refine (map_call (hbridge [zeros 1#usize] (by simp)) _).trans ?_
  simp only [Crypto.fillBytes, bind_assoc, pure_bind,
    Crypto.fill_bytes, List.getElem!_cons_zero, sliceOfVector_val, Crypto.mask]
  -- The one-byte buffer holds the one byte of `Crypto.fill_bytes`.
  exact uniformVector_one_bind (by simp) fun pad => pure (Result.ok (pad, v ^^^ pad))

/-- For `rng ← seed`, the pads and the masked bytes that `mask_pair(rng, v1, v2)` returns have
the distribution of `Crypto.mask_pair(v1, v2)`. -/
theorem mask_pair_bridge {R : Type} (inst : rand_core.RngCore R) (seed : ProbComp R)
    (hspec : Spec.fill_bytes_spec inst)
    (hbridge : fill_bytes_bridge inst seed 2)
    (v1 v2 : U8) :
    (do
      let rng ← seed
      pure (Prod.fst <$> mask_pair inst rng v1 v2))
    =ᵈ
    (do
      let y ← Crypto.mask_pair v1 v2
      pure (Result.ok y)) := by
  -- Without the final state, `mask_pair` is a function of the two buffers that `fillBytes`
  -- fills.
  have hfactor : ∀ rng, Prod.fst <$> mask_pair inst rng v1 v2 =
      (fun filled : List (Slice U8) =>
        ((filled[0]!.val[0]!, v1 ^^^ filled[0]!.val[0]!),
          (filled[1]!.val[0]!,
            (v2 ^^^ (v1 ^^^ filled[0]!.val[0]!)) ^^^ filled[1]!.val[0]!))) <$>
        fillBytes inst rng [zeros 1#usize, zeros 1#usize] := by
    intro rng
    simp only [Spec.mask_pair_spec inst hspec, Spec.mask_pair, Spec.mask, fillBytes,
      resultMap_eq_bind, uncurry_eq, pure_tc_eq, Aeneas.Std.bind_assoc, Aeneas.Std.bind_ok,
      List.getElem!_cons_zero, List.getElem!_cons_succ]
  simp only [hfactor]
  -- The assumption replaces the two filled buffers by uniform bytes.
  refine (map_call (hbridge [zeros 1#usize, zeros 1#usize] (by simp)) _).trans ?_
  simp only [Crypto.fillBytes, bind_assoc, pure_bind,
    List.getElem!_cons_zero, List.getElem!_cons_succ, sliceOfVector_val, Crypto.mask_pair,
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

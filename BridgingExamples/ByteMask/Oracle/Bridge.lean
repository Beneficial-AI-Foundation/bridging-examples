import BridgingExamples.ByteMask.Spec
import BridgingExamples.ByteMask.Oracle.Crypto
import Common.Correspondence
import Common.Metadata
import Common.Oracle.Buffers

/-! Randomness as uniform answers to a fixed list of `fill_bytes` calls. -/

namespace byte_mask.Oracle.Bridge

open Aeneas Aeneas.Std BridgingExamples BridgingExamples.Oracle

/-- Fill each buffer with the extracted `fill_bytes`, passing the generator state from each call to
the next. -/
def fillBytes {R : Type} (inst : rand_core.RngCore R) :
    R → List (Slice U8) → Result (List (Slice U8))
  | _, [] => pure []
  | rng, buffer :: buffers => do
    let (rng1, bytes) ← inst.fill_bytes rng buffer
    let filled ← fillBytes inst rng1 buffers
    pure (bytes :: filled)

/-- The assumed bridge of `fill_bytes`: from a generator state drawn from the distribution `seed`,
it fills the buffers as `Crypto.fill_bytes` does, up to `n` bytes in total. -/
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

/-- From a state drawn from `seed`, `mask` returns what `Crypto.mask` returns.

Preconditions:
* `hspec`: `fill_bytes(rng, n)` returns `n` bytes.
* `hbridge`: for `rng ← seed`, `fill_bytes` returns uniform bytes, up to 1 byte in total.

Postconditions:

      rng ← seed
      ((pad, masked), rng1) ← mask(rng, v)
      return (pad, masked)
    =ᵈ
      pad ←$ U8
      return (pad, v ⊕ pad)
-/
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
    simp only [Spec.mask_spec inst hspec, fillBytes, resultMap_eq_bind,
      uncurry_eq, pure_tc_eq, Aeneas.Std.bind_assoc, Aeneas.Std.bind_ok,
      List.getElem!_cons_zero]
  simp only [hfactor]
  -- The assumption replaces the filled buffer by uniform bytes.
  refine (map_call (hbridge [zeros 1#usize] (by simp)) _).trans ?_
  simp only [Crypto.fillBytes, bind_assoc, pure_bind,
    Crypto.fill_bytes, List.getElem!_cons_zero, sliceOfVector_val, Crypto.mask]
  -- The one-byte buffer holds the one byte of `Crypto.fill_bytes`.
  exact uniformVector_one_bind (by simp) fun pad => pure (Result.ok (pad, v ^^^ pad))

/-- `unmask(pad, masked)` returns `masked ⊕ pad`, as `Crypto.unmask` does. -/
theorem unmask_bridge (pad masked : U8) :
    (pure (unmask pad masked) : ProbComp _)
    =ᵈ
    (do
      let r ← Crypto.unmask pad masked
      pure (Result.ok r)) :=
  bridge_of_spec (Spec.unmask_spec pad masked)

end byte_mask.Oracle.Bridge

import BridgingExamples.ProbSmoke.Spec
import BridgingExamples.ProbSmoke.Oracle.Crypto
import Common.Correspondence
import Common.Metadata
import Common.Oracle.Buffers

/-! Randomness as uniform answers to a fixed list of `fill_bytes` calls. -/

namespace prob_smoke.Oracle.Bridge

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

/-- From a state drawn from `seed`, `fill_random` fills the buffer as `Crypto.fill_random`
does.

Preconditions:
* `hbridge`: for `rng ← seed`, `fill_bytes` returns uniform bytes, up to `|buffer|` bytes in total.

Postconditions:

      rng ← seed
      (rng1, filled) ← fill_random(rng, buffer)
      return filled
    =ᵈ
      bytes ←$ U8^|buffer|
      return bytes
-/
theorem fill_random_bridge {R : Type} (inst : rand_core.RngCore R) (seed : ProbComp R)
    (buffer : Slice U8)
    (hbridge : fill_bytes_bridge inst seed buffer.length) :
    (do
      let rng ← seed
      pure (Prod.snd <$> fill_random inst rng buffer))
    =ᵈ
    (do
      let bytes ← Crypto.fill_random buffer.length
      pure (Result.ok (sliceOfVector buffer bytes))) := by
  -- Without the final state, `fill_random` returns the one buffer that `fillBytes` fills.
  have hfactor : ∀ rng, Prod.snd <$> fill_random inst rng buffer =
      (fun filled : List (Slice U8) => filled[0]!) <$>
        fillBytes inst rng [buffer] := by
    intro rng
    simp only [Spec.fill_random_spec, fillBytes, resultMap_eq_bind, uncurry_eq, pure_tc_eq,
      Aeneas.Std.bind_assoc, Aeneas.Std.bind_ok, List.getElem!_cons_zero]
  simp only [hfactor]
  -- The assumption replaces the filled buffer by uniform bytes.
  refine (map_call (hbridge [buffer] (by simp)) _).trans ?_
  simp only [Crypto.fillBytes, bind_assoc, pure_bind,
    List.getElem!_cons_zero, Crypto.fill_random, Crypto.fill_bytes]
  exact EvalDistEq.rfl

end prob_smoke.Oracle.Bridge

import BridgingExamples.MaskPair.Spec
import BridgingExamples.MaskPair.Oracle.Crypto
import Common.Correspondence
import Common.Metadata
import Common.Oracle.Tape

/-!
# Bridges for `mask` and `mask_pair`, with the generator as an oracle

Aeneas extracts `mask` and `mask_pair` as deterministic functions of a generator
`inst : RngCore R` and a state `rng : R`. Each bridge has three steps.

1. Reduction: the function is an oracle program, run with `inst.fill_bytes`. This holds for every
   generator, with the final state and failures (`mask_eq_prog`, `mask_pair_eq_prog`).
2. Distribution: the program, run with uniform bytes (`unifImpl`), has the distribution of the
   Crypto definition (`maskProg_bridge`, `maskPairProg_bridge`).
3. Bridge: under `fill_bytes_assumption` with a byte budget that bounds the program, the extracted
   function, run from a sampled state with the final state dropped, has the distribution of
   `Result.ok` of the Crypto definition (`mask_bridge` with the budget 1, `mask_pair_bridge` with
   the budget 2).

The `mask_pair` bridge reuses `maskProg`, `mask_eq_run` and `maskProg_bridge`. It does not reuse
`mask_bridge`, because that theorem drops the final state.

`fill_bytes_assumption` is the only Lean assumption on the generator. Two assumptions stay outside
Lean. First, Aeneas extracts the Rust faithfully. Second, the real generator is `fill_bytes` run
from a state with the distribution `seed`, and this state is independent of the inputs. The
oracle definitions are in `Common/Oracle/Rng.lean`.
-/

namespace mask_pair.Oracle.Bridge

open Aeneas Aeneas.Std BridgingExamples BridgingExamples.Oracle mask_pair.Spec
  mask_pair.Lemmas OracleSpec OracleComp

/-- The assumption on `fill_bytes`: for every oracle program `p` that returns a `Result` and has
`ByteBound p n`, `p` run with `fill_bytes` from a state sampled by `seed`, with the final state
dropped, has the distribution of `p` run with `unifImpl`. This is `IdealRng inst.fill_bytes seed n`
unfolded. `IdealRng` states its limits. A generator whose `fill_bytes` is `tapeFill` satisfies it
with the seed `tapeSeed n` (`idealRng_tape`). -/
def rand_core.RngCore.fill_bytes_assumption {R : Type} (inst : rand_core.RngCore R)
    (seed : ProbComp R) (n : ℕ) : Prop :=
  ∀ {α : Type} (p : OracleComp FillSpec (Result α)), ByteBound p n →
    (do let rng ← seed
        pure (Prod.fst <$> runProg inst.fill_bytes p rng)) =ᵈ
    simulateQ unifImpl p

/-! ## `mask` -/

/-- `mask` as an oracle program: one query for `padBuf`, then `maskOut v` on the answer. The
program has no `Result` inside, because the rest of `mask` does not fail (`mask_eq_map`). -/
def maskProg (v : U8) : OracleComp FillSpec (U8 × U8) :=
  maskOut v <$> (liftM (FillSpec.query padBuf) : OracleComp FillSpec _)

/-- For every generator `inst` and state `rng`, `mask inst rng v` is the simulation of
`maskProg v` with `inst.fill_bytes` from `rng`, final state and failures included. -/
theorem mask_eq_run {R : Type} (inst : rand_core.RngCore R) (rng : R) (v : U8) :
    mask inst rng v = (simulateQ (fillImpl inst.fill_bytes) (maskProg v)).run rng := by
  rw [mask_eq_map, maskProg, run_query_map]

/-- For every generator `inst` and state `rng`, `mask inst rng v` is `maskProg v` run with
`inst.fill_bytes` from `rng`, final state and failures included. -/
@[bridge_for mask]
theorem mask_eq_prog {R : Type} (inst : rand_core.RngCore R) (rng : R) (v : U8) :
    mask inst rng v = runProg inst.fill_bytes (Result.ok <$> maskProg v) rng := by
  rw [runProg_ok_map, mask_eq_run]

/-- `maskProg v` asks for at most one byte. -/
theorem maskProg_byteBound (v : U8) : ByteBound (Result.ok <$> maskProg v) 1 := by
  simp [ByteBound, maskProg, padBuf_length]

/-- Run with `unifImpl`, `maskProg v` has the distribution of `Crypto.mask v`. -/
@[bridge_for mask]
theorem maskProg_bridge (v : U8) : simulateQ unifImpl (maskProg v) =ᵈ Crypto.mask v := by
  change (do let w ← $ᵗ (List.Vector U8 padBuf.length)
             pure (maskOut v (sliceOfVector padBuf w))) =ᵈ _
  refine (uniformVector_bind_congr padBuf_length _
    (fun w : List.Vector U8 1 => pure (w.head, v ^^^ w.head)) fun w => ?_).trans ?_
  · conv_lhs => simp only [maskOut, padOf, sliceOfVector_val,
      show w.val = [w.head] from List.Vector.toList_singleton w]
    rfl
  · have h := (SampleableType.map_uniformSample_evalDistEq_of_bijective vectorHead_bijective).map
      (fun x => (x, v ^^^ x))
    simpa [Crypto.mask, map_eq_bind_pure_comp] using h

/-- If `fill_bytes_assumption inst seed 1`, then `mask inst rng v`, with `rng` sampled by `seed`
and the final state dropped, has the distribution of `Result.ok <$> Crypto.mask v`. -/
theorem mask_bridge {R : Type} (inst : rand_core.RngCore R) (seed : ProbComp R)
    (h : rand_core.RngCore.fill_bytes_assumption inst seed 1) (v : U8) :
    (do let rng ← seed
        pure (Prod.fst <$> mask inst rng v)) =ᵈ
    (do let y ← Crypto.mask v
        pure (Result.ok y)) := by
  simp only [mask_eq_prog]
  exact (h _ (maskProg_byteBound v)).trans (by simpa using (maskProg_bridge v).map Result.ok)

/-! ## `mask_pair` -/

/-- `mask_pair` as an oracle program: `maskProg v1`, then `maskProg (v2 ^^^ y.2)` on its output
`y`. -/
def maskPairProg (v1 v2 : U8) : OracleComp FillSpec ((U8 × U8) × (U8 × U8)) := do
  let y ← maskProg v1
  let y' ← maskProg (v2 ^^^ y.2)
  pure (y, y')

/-- For every generator `inst` and state `rng`, `mask_pair inst rng v1 v2` is
`maskPairProg v1 v2` run with `inst.fill_bytes` from `rng`, final state and failures included. -/
@[bridge_for mask_pair]
theorem mask_pair_eq_prog {R : Type} (inst : rand_core.RngCore R) (rng : R) (v1 v2 : U8) :
    mask_pair inst rng v1 v2 = runProg inst.fill_bytes (Result.ok <$> maskPairProg v1 v2) rng := by
  simp only [mask_pair_eq, runProg_ok_map, maskPairProg, simulateQ_bind, simulateQ_pure,
    StateT.run_bind, StateT.run_pure, mask_eq_run]
  rfl

/-- `maskPairProg v1 v2` asks for at most two bytes. -/
theorem maskPairProg_byteBound (v1 v2 : U8) : ByteBound (Result.ok <$> maskPairProg v1 v2) 2 := by
  simp [ByteBound, maskPairProg, maskProg, padBuf_length]

/-- Run with `unifImpl`, `maskPairProg v1 v2` has the distribution of `Crypto.mask_pair v1 v2`. -/
@[bridge_for mask_pair]
theorem maskPairProg_bridge (v1 v2 : U8) :
    simulateQ unifImpl (maskPairProg v1 v2) =ᵈ Crypto.mask_pair v1 v2 := by
  simp only [maskPairProg, Crypto.mask_pair, simulateQ_bind, simulateQ_pure]
  exact (maskProg_bridge v1).bind_congr fun y => (maskProg_bridge _).bind_left _

/-- If `fill_bytes_assumption inst seed 2`, then `mask_pair inst rng v1 v2`, with `rng` sampled by
`seed` and the final state dropped, has the distribution of
`Result.ok <$> Crypto.mask_pair v1 v2`. -/
theorem mask_pair_bridge {R : Type} (inst : rand_core.RngCore R) (seed : ProbComp R)
    (h : rand_core.RngCore.fill_bytes_assumption inst seed 2) (v1 v2 : U8) :
    (do let rng ← seed
        pure (Prod.fst <$> mask_pair inst rng v1 v2)) =ᵈ
    (do let y ← Crypto.mask_pair v1 v2
        pure (Result.ok y)) := by
  simp only [mask_pair_eq_prog]
  exact (h _ (maskPairProg_byteBound v1 v2)).trans
    (by simpa using (maskPairProg_bridge v1 v2).map Result.ok)

end mask_pair.Oracle.Bridge

import BridgingExamples.ByteMask.Spec
import BridgingExamples.ByteMask.Oracle.Crypto
import Common.Correspondence
import Common.Metadata
import Common.Oracle.Tape

/-!
# Bridge for `mask`, with the generator as an oracle

Aeneas extracts `mask` as a deterministic function of a generator `inst : RngCore R` and a state
`rng : R`. The bridge to `Crypto.mask` has three steps.

1. `mask_eq_prog`: for every generator `inst` and state `rng`, `mask inst rng v` is equal to
   `runProg inst.fill_bytes (Result.ok <$> maskProg v) rng`. Both sides are `Result` values, so the
   equality covers every outcome of `fill_bytes`: an answer with its new state, a failure or a
   divergence. `runProg` takes only programs that return a `Result`, so `maskProg v` is wrapped in
   `Result.ok`.
2. `maskProg_bridge`: `maskProg`, run with uniform bytes (`unifImpl`), has the distribution of
   `Crypto.mask v`.
3. `mask_bridge`: under `fill_bytes_assumption`, the extracted `mask`, run from a sampled state
   and with the final state dropped, has the distribution of `Result.ok <$> Crypto.mask v`.

`fill_bytes_assumption` is the only Lean assumption on the generator. Two assumptions stay outside
Lean. First, Aeneas extracts `mask` faithfully. Second, the real generator is `fill_bytes` run
from a state with the distribution `seed`, and this state is independent of the input `v`. The
oracle definitions are in `Common/Oracle/Rng.lean`.
-/

namespace byte_mask.Oracle.Bridge

open Aeneas Aeneas.Std BridgingExamples BridgingExamples.Oracle byte_mask.Spec OracleSpec
  OracleComp

/-! ## `mask` as an oracle program -/

/-- `mask` as an oracle program. It asks the oracle once to fill `padBuf`, the one-byte zero buffer
that `mask` passes to `fill_bytes`. From the answer `b`, it reads the pad `padOf b` and returns the
pad and `v ^^^ pad`. This is `Crypto.mask v`, with the query in place of the uniform sample. -/
def maskProg (v : U8) : OracleComp FillSpec (U8 × U8) := do
  let b ← (liftM (FillSpec.query padBuf) : OracleComp FillSpec _)
  let pad := padOf b
  pure (pad, v ^^^ pad)

/-- `maskProg v` is `maskOut v` applied to the answer of the query. -/
theorem maskProg_eq_map (v : U8) :
    maskProg v = maskOut v <$> (liftM (FillSpec.query padBuf) : OracleComp FillSpec _) := by
  simp only [maskProg, map_eq_bind_pure_comp]
  rfl

/-- For every generator `inst` and state `rng`, `mask inst rng v` is `Result.ok <$> maskProg v`
run with `inst.fill_bytes` from `rng`. Both sides are `Result` values. If `fill_bytes` fails or
diverges, both sides return that failure or divergence. Otherwise both return the same value and
state. -/
@[bridge_for mask]
theorem mask_eq_prog {R : Type} (inst : rand_core.RngCore R) (rng : R) (v : U8) :
    mask inst rng v = runProg inst.fill_bytes (Result.ok <$> maskProg v) rng := by
  rw [runProg_ok_map, mask_eq_map, maskProg_eq_map, run_query_map]

/-- `Result.ok <$> maskProg v` asks for at most one byte. -/
theorem maskProg_byteBound (v : U8) : ByteBound (Result.ok <$> maskProg v) 1 := by
  simp [ByteBound, maskProg_eq_map, padBuf]

/-- Run with `unifImpl`, `maskProg v` has the distribution of `Crypto.mask v`. This theorem is
about the model only. `mask_bridge` combines it with `mask_eq_prog` to state the distribution of
the extracted `mask`. -/
theorem maskProg_bridge (v : U8) : simulateQ unifImpl (maskProg v) =ᵈ Crypto.mask v := by
  change (uniformSample (List.Vector U8 1) >>= fun w =>
    pure (maskOut v (sliceOfVector padBuf w))) =ᵈ _
  refine ((SampleableType.evalDistEq_uniformSample_vector_succ 0).bind_left _).trans ?_
  simp only [bind_assoc, pure_bind]
  refine EvalDistEq.bind_right _ fun x => ?_
  simp [maskOut, padOf, sliceOfVector, padBuf]
  apply EvalDistEq.map_const

/-- The assumption on `fill_bytes`: for every oracle program `p : OracleComp FillSpec (Result α)`
with `ByteBound p n`, `p` run with `inst.fill_bytes` from a state sampled by `seed`, with the final
state dropped, has the distribution of `simulateQ unifImpl p`. This is
`IdealRng inst.fill_bytes seed n` unfolded. `IdealRng` states its limits. A generator whose
`fill_bytes` is `tapeFill` satisfies it with the seed `tapeSeed n` (`idealRng_tape`). -/
def rand_core.RngCore.fill_bytes_assumption {R : Type} (inst : rand_core.RngCore R)
    (seed : ProbComp R) (n : ℕ) : Prop :=
  ∀ {α : Type} (p : OracleComp FillSpec (Result α)), ByteBound p n →
    (do let rng ← seed
        pure (Prod.fst <$> runProg inst.fill_bytes p rng)) =ᵈ
    simulateQ unifImpl p

/-- The bridge theorem for the extracted `mask`. If `fill_bytes_assumption inst seed 1`, then
`mask inst rng v`, with `rng` sampled by `seed` and the final state dropped, has the distribution
of `Result.ok <$> Crypto.mask v`. The proof combines `mask_eq_prog` and `maskProg_bridge`. The
theorem covers one call of `mask`. -/
theorem mask_bridge {R : Type} (inst : rand_core.RngCore R) (seed : ProbComp R)
    (h : rand_core.RngCore.fill_bytes_assumption inst seed 1) (v : U8) :
    (do let rng ← seed
        pure (Prod.fst <$> mask inst rng v)) =ᵈ
    (do let y ← Crypto.mask v
        pure (Result.ok y)) := by
  simp only [mask_eq_prog]
  exact (h _ (maskProg_byteBound v)).trans (by simpa using (maskProg_bridge v).map Result.ok)

/-- `unmask pad masked` has the distribution of `Result.ok <$> Crypto.unmask pad masked`. -/
theorem unmask_bridge (pad masked : U8) :
    (pure (unmask pad masked) : ProbComp _) =ᵈ
    (do let r ← Crypto.unmask pad masked
        pure (Result.ok r)) :=
  bridge_of_spec (Spec.unmask_spec pad masked)

end byte_mask.Oracle.Bridge

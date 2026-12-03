import BridgingExamples.ByteMask.Oracle.Spec
import BridgingExamples.ByteMask.Oracle.Crypto
import Common.Correspondence
import Common.Metadata
import Common.Oracle.Tape

/-!
# Bridge for `mask`, with the generator as an oracle

Aeneas extracts `mask` as a deterministic function of a generator `inst : RngCore R` and a state
`rng : R`. The bridge to `Crypto.mask` has three steps.

1. `mask_eq_prog`: `mask` is the oracle program `maskProg`, run with `inst.fill_bytes`. This holds
   for every generator, with the final state and failures. It follows from `mask_eq_map`, the
   spec of `mask` in `Spec.lean`, with generic lemmas.
2. `maskProg_bridge`: `maskProg`, run with uniform bytes (`unifImpl`), has the distribution of
   `Crypto.mask v`.
3. `mask_bridge`: under `fill_bytes_assumption`, the extracted `mask`, run from a sampled state,
   has the distribution of `Result.ok <$> Crypto.mask v`.

`mask_twice_bridge` follows the same steps for two calls on one generator, with the two-query
program `maskTwiceProg` and the assumption with the budget 2.

`fill_bytes_assumption` is the only Lean assumption on the generator. Two assumptions stay outside
Lean. First, Aeneas extracts `mask` faithfully. Second, the real generator is `fill_bytes` run
from a state with the distribution `seed`, and this state is independent of the input `v`. The
oracle definitions are in `Common/Oracle/Rng.lean`.
-/

namespace byte_mask.Oracle.Bridge

open Aeneas Aeneas.Std BridgingExamples BridgingExamples.Oracle byte_mask.Oracle.Spec OracleSpec
  OracleComp

/-! ## `mask` as an oracle program -/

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

/-- `List.Vector.head` is a bijection from byte vectors of length 1 to bytes. -/
theorem head_bijective : Function.Bijective (List.Vector.head : List.Vector U8 1 → U8) := by
  refine ⟨fun a b h => ?_, fun x => ⟨x ::ᵥ List.Vector.nil, by simp⟩⟩
  rw [← List.Vector.cons_head_tail a, ← List.Vector.cons_head_tail b, h,
    List.Vector.eq_nil a.tail, List.Vector.eq_nil b.tail]

/-- Run with `unifImpl`, `maskProg v` has the distribution of `Crypto.mask v`. -/
@[bridge_for mask]
theorem maskProg_bridge (v : U8) : simulateQ unifImpl (maskProg v) =ᵈ Crypto.mask v := by
  have e : simulateQ unifImpl (maskProg v) =
      (do let w ← $ᵗ (List.Vector U8 padBuf.length)
          pure (maskOut v (sliceOfVector padBuf w))) := by
    simp [maskProg, unifImpl]
    rfl
  rw [e]
  refine (uniformVector_bind_congr padBuf_length _
    (fun w : List.Vector U8 1 => pure (w.head, v ^^^ w.head)) fun w => ?_).trans ?_
  · simp only [maskOut, padOf, sliceOfVector_val]
    obtain ⟨l, hl⟩ := w
    rw [padBuf_length] at hl
    match l, hl with
    | [x], _ => rfl
  · have h := (SampleableType.map_uniformSample_evalDistEq_of_bijective head_bijective).map
      (fun x => (x, v ^^^ x))
    simpa [Crypto.mask, map_eq_bind_pure_comp] using h

/-- The assumption on `fill_bytes`: from a state sampled by `seed`, it answers every oracle program
with `ByteBound p n` as `unifImpl` does, in distribution. This is `IdealRng inst.fill_bytes seed n`
unfolded. `IdealRng` states its limits. A generator whose `fill_bytes` is `tapeFill` satisfies it
with the seed `tapeSeed n` (`idealRng_tape`). -/
def rand_core.RngCore.fill_bytes_assumption {R : Type} (inst : rand_core.RngCore R)
    (seed : ProbComp R) (n : ℕ) : Prop :=
  ∀ {α : Type} (p : OracleComp FillSpec (Result α)), ByteBound p n →
    (do let rng ← seed
        pure (Prod.fst <$> runProg inst.fill_bytes p rng)) =ᵈ
    simulateQ unifImpl p

/-- If `fill_bytes_assumption inst seed 1`, then `mask inst rng v`, with `rng` sampled by `seed`
and the final state dropped, has the distribution of `Result.ok <$> Crypto.mask v`. The theorem
covers one call of `mask`. -/
theorem mask_bridge {R : Type} (inst : rand_core.RngCore R) (seed : ProbComp R)
    (h : rand_core.RngCore.fill_bytes_assumption inst seed 1) (v : U8) :
    (do let rng ← seed
        pure (Prod.fst <$> mask inst rng v)) =ᵈ
    (do let y ← Crypto.mask v
        pure (Result.ok y)) := by
  simp only [mask_eq_prog]
  exact (h _ (maskProg_byteBound v)).trans (by simpa using (maskProg_bridge v).map Result.ok)

/-! ## Two calls of `mask` -/

/-- Two calls of `mask` as one oracle program: `maskProg v`, then `maskProg (v' y)` on its
output `y`. -/
def maskTwiceProg (v : U8) (v' : U8 × U8 → U8) :
    OracleComp FillSpec ((U8 × U8) × (U8 × U8)) := do
  let y ← maskProg v
  let y' ← maskProg (v' y)
  pure (y, y')

/-- For every generator `inst` and state `rng`, two calls of `mask` on one generator, the second
from the state that the first returns, are `maskTwiceProg v v'` run with `inst.fill_bytes` from
`rng`, final state and failures included. -/
theorem mask_twice_eq_prog {R : Type} (inst : rand_core.RngCore R) (rng : R) (v : U8)
    (v' : U8 × U8 → U8) :
    Aeneas.Std.bind (mask inst rng v) (fun q =>
      Aeneas.Std.bind (mask inst q.2 (v' q.1)) fun r => Result.ok ((q.1, r.1), r.2)) =
    runProg inst.fill_bytes (Result.ok <$> maskTwiceProg v v') rng := by
  simp only [runProg_ok_map, maskTwiceProg, simulateQ_bind, simulateQ_pure, StateT.run_bind,
    StateT.run_pure, mask_eq_run]
  rfl

/-- `maskTwiceProg v v'` asks for at most two bytes. -/
theorem maskTwiceProg_byteBound (v : U8) (v' : U8 × U8 → U8) :
    ByteBound (Result.ok <$> maskTwiceProg v v') 2 := by
  simp [ByteBound, maskTwiceProg, maskProg, padBuf_length]

/-- Run with `unifImpl`, `maskTwiceProg v v'` has the distribution of `y ← Crypto.mask v` followed
by `y' ← Crypto.mask (v' y)`. -/
theorem maskTwiceProg_bridge (v : U8) (v' : U8 × U8 → U8) :
    simulateQ unifImpl (maskTwiceProg v v') =ᵈ
    (do let y ← Crypto.mask v
        let y' ← Crypto.mask (v' y)
        pure (y, y')) := by
  simp only [maskTwiceProg, simulateQ_bind, simulateQ_pure]
  exact (maskProg_bridge v).bind_congr fun y => (maskProg_bridge (v' y)).bind_left _

/-- Two calls of `mask` on one generator: the second call starts from the state that the first
returns, and its input `v' y` can depend on the output `y` of the first. If
`fill_bytes_assumption inst seed 2`, then the two calls, with `rng` sampled by `seed` and the final
state dropped, have the distribution of `y ← Crypto.mask v` followed by `y' ← Crypto.mask (v' y)`.
The proof does not use `mask_bridge`: it needs the two-query program `maskTwiceProg` and its own
lemmas. -/
theorem mask_twice_bridge {R : Type} (inst : rand_core.RngCore R) (seed : ProbComp R)
    (h : rand_core.RngCore.fill_bytes_assumption inst seed 2) (v : U8) (v' : U8 × U8 → U8) :
    (do let rng ← seed
        pure (Prod.fst <$> Aeneas.Std.bind (mask inst rng v) fun q =>
          Aeneas.Std.bind (mask inst q.2 (v' q.1)) fun r => Result.ok ((q.1, r.1), r.2))) =ᵈ
    (do let y ← Crypto.mask v
        let y' ← Crypto.mask (v' y)
        pure (Result.ok (y, y'))) := by
  simp only [mask_twice_eq_prog]
  exact (h _ (maskTwiceProg_byteBound v v')).trans
    (by simpa using (maskTwiceProg_bridge v v').map Result.ok)

/-! ## The extracted `mask_pair` -/

/-- The extracted `mask_pair` calls `mask` twice on one generator, the second time on
`v2 ^^^ y.2`, where `y` is the output of the first call. If `fill_bytes_assumption inst seed 2`,
then `mask_pair inst rng v1 v2`, with `rng` sampled by `seed` and the final state dropped, has the
distribution of `y ← Crypto.mask v1` followed by `y' ← Crypto.mask (v2 ^^^ y.2)`. The proof
rewrites `mask_pair` to two calls of `mask` (`mask_pair_eq`) and applies `mask_twice_bridge`. -/
theorem mask_pair_bridge {R : Type} (inst : rand_core.RngCore R) (seed : ProbComp R)
    (h : rand_core.RngCore.fill_bytes_assumption inst seed 2) (v1 v2 : U8) :
    (do let rng ← seed
        pure (Prod.fst <$> mask_pair inst rng v1 v2)) =ᵈ
    (do let y ← Crypto.mask v1
        let y' ← Crypto.mask (v2 ^^^ y.2)
        pure (Result.ok (y, y'))) := by
  simp only [mask_pair_eq]
  exact mask_twice_bridge inst seed h v1 (fun y => v2 ^^^ y.2)

/-- `unmask pad masked` has the distribution of `Result.ok <$> Crypto.unmask pad masked`. -/
theorem unmask_bridge (pad masked : U8) :
    (pure (unmask pad masked) : ProbComp _) =ᵈ
    (do let r ← Crypto.unmask pad masked
        pure (Result.ok r)) :=
  bridge_of_spec (Spec.unmask_spec pad masked)

end byte_mask.Oracle.Bridge

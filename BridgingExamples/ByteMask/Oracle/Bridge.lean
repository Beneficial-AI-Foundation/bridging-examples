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
   for every generator, with the final state and failures.
2. `maskProg_bridge`: `maskProg`, run with uniform bytes (`unifImpl`), has the distribution of
   `Result.ok <$> Crypto.mask v`.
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

/-- The stateless generator whose `fill_bytes` returns `b`. Its other methods fail, and `mask`
does not call them. -/
def constRng (b : Slice U8) : rand_core.RngCore Unit where
  next_u32 _ := Result.fail .panic
  next_u64 _ := Result.fail .panic
  fill_bytes := constFill b

/-- `maskRest v b`: the extracted `mask` on `v`, with `b` as the answer of `fill_bytes`. -/
def maskRest (v : U8) (b : Slice U8) : Result (U8 × U8) := do
  let (p, _) ← mask (constRng b) () v
  Result.ok p

/-- `mask` as an oracle program: one query for `padBuf`, then `maskRest` on the answer. -/
def maskProg (v : U8) : OracleComp FillSpec (Result (U8 × U8)) := do
  let b ← (liftM (FillSpec.query padBuf) : OracleComp FillSpec _)
  return maskRest v b

/-- For every generator `inst` and state `rng`, `mask inst rng v` is `maskProg v` run with
`inst.fill_bytes` from `rng`, final state and failures included. -/
@[bridge_for mask]
theorem mask_eq_prog {R : Type} (inst : rand_core.RngCore R) (rng : R) (v : U8) :
    mask inst rng v = runProg inst.fill_bytes (maskProg v) rng := by
  rw [maskProg, runProg_query]
  simp only [maskRest, mask, constRng, constFill, lift, Array.to_slice_mut, padBuf,
    Aeneas.Std.bind_assoc, Aeneas.Std.bind_ok, uncurry_eq]

/-- `maskProg v` asks for at most one byte. -/
theorem maskProg_byteBound (v : U8) : ByteBound (maskProg v) 1 := by
  simp [ByteBound, maskProg, padBuf_length]

/-- If `b` is the one byte `x`, then `maskRest v b` returns the pad `x` and `v ^^^ x`. -/
theorem maskRest_of_val (v x : U8) (b : Slice U8) (hb : b.val = [x]) :
    maskRest v b = Result.ok (x, v ^^^ x) := by
  simp only [maskRest, mask, constRng, constFill, lift, Array.to_slice_mut,
    Aeneas.Std.bind_assoc, Aeneas.Std.bind_ok, uncurry_eq]
  simp [Array.from_slice, Array.index_usize, hb]

/-- `List.Vector.head` is a bijection from byte vectors of length 1 to bytes. -/
theorem head_bijective : Function.Bijective (List.Vector.head : List.Vector U8 1 → U8) := by
  refine ⟨fun a b h => ?_, fun x => ⟨x ::ᵥ List.Vector.nil, by simp⟩⟩
  rw [← List.Vector.cons_head_tail a, ← List.Vector.cons_head_tail b, h,
    List.Vector.eq_nil a.tail, List.Vector.eq_nil b.tail]

/-- Run with `unifImpl`, `maskProg v` has the distribution of `Result.ok <$> Crypto.mask v`. -/
@[bridge_for mask]
theorem maskProg_bridge (v : U8) :
    simulateQ unifImpl (maskProg v) =ᵈ
    (do let y ← Crypto.mask v
        pure (Result.ok y)) := by
  have e : simulateQ unifImpl (maskProg v) =
      (do let w ← $ᵗ (List.Vector U8 padBuf.length)
          pure (maskRest v (sliceOfVector padBuf w))) := by
    simp [maskProg, unifImpl]
    rfl
  rw [e]
  refine (uniformVector_bind_congr padBuf_length _
    (fun w : List.Vector U8 1 => pure (Result.ok (w.head, v ^^^ w.head))) ?_).trans ?_
  · intro w
    congr 1
    apply maskRest_of_val
    rw [sliceOfVector_val]
    obtain ⟨l, hl⟩ := w
    rw [padBuf_length] at hl
    match l, hl with
    | [x], _ => rfl
  · have h := (SampleableType.map_uniformSample_evalDistEq_of_bijective head_bijective).map
      (fun x => Result.ok (x, v ^^^ x))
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
  exact (h (maskProg v) (maskProg_byteBound v)).trans (maskProg_bridge v)

/-! ## Two calls of `mask` -/

/-- The second call of `mask` in `maskTwiceProg`. If the first call returns `y`, mask `v' y` with
`maskProg` and pair the two results. A failure or divergence `r` of the first call ends the run
with `r`. `Result` is not an inductive type, so the case split goes through `Result.match`. -/
def maskTwiceRest (v' : U8 × U8 → U8) (r : Result (U8 × U8)) :
    OracleComp FillSpec (Result ((U8 × U8) × (U8 × U8))) :=
  match r.match with
  | .ok y => (fun r' => Aeneas.Std.bind r' fun y' => Result.ok (y, y')) <$> maskProg (v' y)
  | _ => pure (Aeneas.Std.bind r fun _ => Result.div)

/-- Two calls of `mask` as one oracle program: `maskProg v`, then `maskProg (v' y)` on its
output `y`. -/
def maskTwiceProg (v : U8) (v' : U8 × U8 → U8) :
    OracleComp FillSpec (Result ((U8 × U8) × (U8 × U8))) :=
  maskProg v >>= maskTwiceRest v'

/-- For every generator `inst` and state `rng`, two calls of `mask` on one generator, the second
from the state that the first returns, are `maskTwiceProg v v'` run with `inst.fill_bytes` from
`rng`, final state and failures included. -/
theorem mask_twice_eq_prog {R : Type} (inst : rand_core.RngCore R) (rng : R) (v : U8)
    (v' : U8 × U8 → U8) :
    Aeneas.Std.bind (mask inst rng v) (fun q =>
      Aeneas.Std.bind (mask inst q.2 (v' q.1)) fun r => Result.ok ((q.1, r.1), r.2)) =
    runProg inst.fill_bytes (maskTwiceProg v v') rng := by
  have hok : ∀ {γ : Type} (x : γ), (pure x : Result γ) = Result.ok x := fun _ => rfl
  have hbind : ∀ {γ δ : Type} (x : Result γ) (f : γ → Result δ),
      x >>= f = Aeneas.Std.bind x f := fun _ _ => rfl
  have hmap : ∀ {γ δ : Type} (f : γ → δ) (x : Result γ),
      f <$> x = Aeneas.Std.bind x fun a => Result.ok (f a) := fun _ _ => rfl
  simp only [mask_eq_prog, runProg, maskTwiceProg, simulateQ_bind, StateT.run_bind, hbind]
  generalize (simulateQ (fillImpl inst.fill_bytes) (maskProg v)).run rng = X
  induction X using resultCases with
  | ok q =>
    obtain ⟨r, rng1⟩ := q
    induction r using resultCases with
    | ok y =>
      simp only [Aeneas.Std.bind_ok, maskTwiceRest, Result.match.ok, simulateQ_map,
        StateT.run_map, hmap, Aeneas.Std.bind_assoc]
      simp only [uncurry_eq, Aeneas.Std.bind_ok]
      generalize (simulateQ (fillImpl inst.fill_bytes) (maskProg (v' y))).run rng1 = Y
      induction Y using resultCases with
      | ok q => obtain ⟨r, rng2⟩ := q; induction r using resultCases <;> simp
      | fail e => simp
      | div => simp
    | fail e => simp [maskTwiceRest, hok]
    | div => simp [maskTwiceRest, hok]
  | fail e => simp
  | div => simp

/-- `maskTwiceProg v v'` asks for at most two bytes. -/
theorem maskTwiceProg_byteBound (v : U8) (v' : U8 × U8 → U8) :
    ByteBound (maskTwiceProg v v') 2 := by
  simp only [ByteBound, maskTwiceProg, maskProg, bind_assoc, pure_bind,
    isQueryBound_query_bind_iff, padBuf_length]
  refine ⟨by omega, fun b => ?_⟩
  induction maskRest v b using resultCases <;>
    simp [maskTwiceRest, maskProg, padBuf_length]

/-- Run with `unifImpl`, `maskTwiceProg v v'` has the distribution of `y ← Crypto.mask v` followed
by `y' ← Crypto.mask (v' y)`. -/
theorem maskTwiceProg_bridge (v : U8) (v' : U8 × U8 → U8) :
    simulateQ unifImpl (maskTwiceProg v v') =ᵈ
    (do let y ← Crypto.mask v
        let y' ← Crypto.mask (v' y)
        pure (Result.ok (y, y'))) := by
  rw [maskTwiceProg, simulateQ_bind]
  refine ((maskProg_bridge v).bind_left (simulateQ unifImpl ∘ maskTwiceRest v')).trans ?_
  simp only [bind_assoc, pure_bind, Function.comp, maskTwiceRest, Result.match.ok, simulateQ_map]
  refine EvalDistEq.bind_right _ fun y => ?_
  refine ((maskProg_bridge (v' y)).map _).trans ?_
  simp only [map_bind, map_pure, Aeneas.Std.bind_ok]
  exact EvalDistEq.rfl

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
  exact (h (maskTwiceProg v v') (maskTwiceProg_byteBound v v')).trans (maskTwiceProg_bridge v v')

/-- `unmask pad masked` has the distribution of `Result.ok <$> Crypto.unmask pad masked`. -/
theorem unmask_bridge (pad masked : U8) :
    (pure (unmask pad masked) : ProbComp _) =ᵈ
    (do let r ← Crypto.unmask pad masked
        pure (Result.ok r)) :=
  bridge_of_spec (Spec.unmask_spec pad masked)

end byte_mask.Oracle.Bridge

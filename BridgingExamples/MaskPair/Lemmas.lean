import Common.Result
import Common.Correspondence
import Common.Oracle.Rng

/-!
# Generic lemmas for the Mask Pair bridges

These lemmas do not mention the example.

* `bind_eq_map_of_spec` turns a demonic spec of the rest of a function, after its generator call,
  into an equation. `Spec.lean` uses it for `mask`.
* `bind_call_states` chains two Entropy bridges on one generator.
* `runProg_ok_map` and `run_query_map` compute oracle programs without `Result` inside. The
  Oracle bridge uses them.
-/

namespace mask_pair.Lemmas

open Aeneas Aeneas.Std BridgingExamples BridgingExamples.Oracle OracleSpec OracleComp

/-- If `k a` returns `g a` for every `a`, then `x >>= k` is `g <$> x` for every result `x`,
including failure and divergence. -/
theorem bind_eq_map_of_spec {α β : Type} (x : Aeneas.Std.Result α) {k : α → Aeneas.Std.Result β}
    {g : α → β} (h : ∀ a, Aeneas.Std.WP.spec (k a) (· = g a)) : Aeneas.Std.bind x k = g <$> x := by
  induction x using resultCases with
  | ok a => obtain ⟨_, hk, rfl⟩ := returns (h a); simpa using hk
  | fail e => simp
  | div => simp

/-- Composition of Entropy bridges for two successive calls on one generator. `hf`: `f`, run
from a state drawn from `statesRng n`, has the distribution of `Result.ok (x, state)`, where
`(x, m)` is drawn from `X` and `state` from `statesRng m`. `hg`: the same for `g x` and `Y x m`,
from `statesRng m`, for every `(x, m)` in the support of `X`. Conclusion: the same for `f`
followed by `g` and `X` followed by `Y`, from `statesRng n`, with the output `(x, y)`. -/
theorem bind_call_states {R α β : Type} (statesRng : ℕ → ProbComp R) (n : ℕ)
    (f : R → Result (α × R)) (X : ProbComp (α × ℕ))
    (hf : (do let state ← statesRng n
              pure (f state)) =ᵈ
          (do let (x, m) ← X
              let state ← statesRng m
              pure (Result.ok (x, state))))
    (g : α → R → Result (β × R)) (Y : α → ℕ → ProbComp (β × ℕ))
    (hg : ∀ x m, (x, m) ∈ support X →
      (do let state ← statesRng m
          pure (g x state)) =ᵈ
      (do let (y, m') ← Y x m
          let state ← statesRng m'
          pure (Result.ok (y, state)))) :
    (do let state ← statesRng n
        pure (f state >>= fun q => g q.1 q.2 >>= fun r => Result.ok ((q.1, r.1), r.2))) =ᵈ
    (do let (x, m) ← X
        let (y, m') ← Y x m
        let state ← statesRng m'
        pure (Result.ok ((x, y), state))) := by
  refine (bind_call hf _).trans ?_
  rw [bind_assoc]
  refine OracleComp.EvalDistEq.bind_congr_of_support X fun ⟨x, m⟩ hxm => ?_
  simp only [bind_assoc, pure_bind, bind_tc_ok]
  refine (bind_call (hg x m hxm) _).trans ?_
  rw [bind_assoc]
  refine EvalDistEq.bind_right _ fun ⟨y, m'⟩ => ?_
  simp only [bind_assoc, pure_bind, bind_tc_ok]
  exact EvalDistEq.rfl

/-- For every program `p`, `runProg fill (Result.ok <$> p)` is the simulation of `p` with
`fill`. -/
theorem runProg_ok_map {R α : Type} (fill : Fill R) (p : OracleComp FillSpec α) (rng : R) :
    runProg fill (Result.ok <$> p) rng = (simulateQ (fillImpl fill) p).run rng := by
  simp only [runProg, simulateQ_map, StateT.run_map]
  generalize (simulateQ (fillImpl fill) p).run rng = X
  induction X using resultCases <;> simp

/-- The simulation of one query `s` followed by `f` on the answer: call `fill rng s`, and return
`f` of the filled buffer and the new state. -/
theorem run_query_map {R α : Type} (fill : Fill R) (s : Slice U8) (f : Slice U8 → α) (rng : R) :
    (simulateQ (fillImpl fill)
        (f <$> (liftM (FillSpec.query s) : OracleComp FillSpec _))).run rng =
      (fun p => (f p.2, p.1)) <$> fill rng s := by
  simp only [simulateQ_map, simulateQ_spec_query, StateT.run_map]
  show Aeneas.Std.bind (Aeneas.Std.bind (fill rng s) fun p => Result.ok (p.2, p.1))
    (fun q => Result.ok (f q.1, q.2)) = _
  simp only [Aeneas.Std.bind_assoc, Aeneas.Std.bind_ok]
  rfl

end mask_pair.Lemmas

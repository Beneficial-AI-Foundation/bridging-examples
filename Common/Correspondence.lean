import Common.Result
import Common.Byte
import VCVio.EvalDist.EvalDistEq
import VCVio.OracleComp.Constructions.SampleableType.Measure

open Aeneas.Std

namespace BridgingExamples

/-- A deterministic bridge from a functional specification. -/
theorem bridge_of_spec {α : Type} {m : Result α} {value : α} (h : WP.spec m (· = value)) :
    (pure m : ProbComp (Result α)) =ᵈ
    (do let result ← (pure value : ProbComp α)
        pure (Result.ok result)) := by
  obtain ⟨_, hm, rfl⟩ := returns h
  simp [hm]

/-- Continue after a call whose distribution on `entropy` is known. -/
theorem bind_call {R α β : Type} {entropy : ProbComp R} {call : R → Result α}
    {outcome : ProbComp (Result α)}
    (h : (do let state ← entropy; pure (call state)) =ᵈ outcome) (k : α → Result β) :
    (do let state ← entropy
        pure (call state >>= k)) =ᵈ
    (do let result ← outcome
        pure (result >>= k)) := by
  have := h.map (fun result => result >>= k)
  simpa only [map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_def] using this

/-- Bridges for successive calls on one generator compose. Let `statesRng m` be the distribution
of the generator state when `m` bytes can still be drawn. Assume:
* `f`, from a state drawn from `statesRng n`, returns what `X` returns and a state drawn from
  `statesRng m`, where `m` is the number that `X` returns;
* for every output `(x, m)` of `X`, `g x`, from a state drawn from `statesRng m`, returns what
  `Y x m` returns and a state drawn from `statesRng m'`, where `m'` is the number that `Y x m`
  returns.

Then `f` followed by `g` on the state that `f` returns has the same form: it returns what `X`
followed by `Y` returns and a state drawn from `statesRng m'`. -/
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

/-- Uniform byte vectors of equal lengths have the same distribution. A buffer's length is
often known only as an equation, such as the length of the slice of a one-byte array. -/
theorem uniformVector_bind_congr {γ : Type} {m k : ℕ} (h : m = k)
    (f : List.Vector U8 m → ProbComp γ) (g : List.Vector U8 k → ProbComp γ)
    (hfg : ∀ v : List.Vector U8 m, f v = g ⟨v.val, h ▸ v.property⟩) :
    (uniformSample (List.Vector U8 m) >>= f) =ᵈ (uniformSample (List.Vector U8 k) >>= g) := by
  subst h
  have : f = g := funext fun v => hfg v
  rw [this]

end BridgingExamples

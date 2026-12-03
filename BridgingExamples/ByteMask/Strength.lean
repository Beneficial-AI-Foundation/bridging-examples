import BridgingExamples.ByteMask.Oracle.Bridge
import BridgingExamples.ByteMask.Entropy.Bridge

/-!
# The Entropy and Oracle assumptions on `fill_bytes`

The Entropy assumption is the stronger one. If `rngCore` satisfies the Entropy assumption with the
family `statesRng`, then it satisfies the Oracle assumption with the seed `statesRng n` and the
budget `n`, for every `n` (`oracle_of_entropy`).

The converse is false. The stuck generator `stuckRng` has one byte of state. Its `fill_bytes`
fills the buffer with copies of the state and keeps the state. With a uniform state:

* it satisfies the Oracle assumption with the budget 1 (`oracle_stuckRng`);
* it satisfies the Entropy assumption for no family (`not_entropy_stuckRng`).

`stuckRng` also shows that the Oracle budget matters. Two calls of `mask` on it use the same pad
(`mask_twice_stuckRng`). So the two calls do not have the distribution of two independent calls
of `Crypto.mask` (`not_mask_twice_stuckRng`), and the Oracle assumption with the budget 2 is false
(`not_oracle_stuckRng_two`).
-/

namespace byte_mask.Strength

open Aeneas Aeneas.Std BridgingExamples BridgingExamples.Oracle OracleSpec OracleComp
open byte_mask.Oracle.Spec (padBuf padBuf_length mask_spec)

/-- `Prod.fst <$> runProg fill p rng` drops the final state of the simulation of `p` and flattens
the nested `Result`. -/
theorem fst_runProg {R α : Type} (fill : Fill R) (p : OracleComp FillSpec (Result α)) (rng : R) :
    Prod.fst <$> runProg fill p rng =
      (Prod.fst <$> (simulateQ (fillImpl fill) p).run rng) >>= id := by
  have hok : ∀ {γ : Type} (x : γ), Result.ok x = pure x := fun _ => rfl
  have hbind : ∀ {γ δ : Type} (x : Result γ) (f : γ → Result δ),
      Aeneas.Std.bind x f = x >>= f := fun _ _ => rfl
  simp only [runProg, hok, hbind, map_bind, bind_map_left, map_pure, bind_pure, uncurry, id]

/-! ## The Entropy assumption implies the Oracle assumption -/

/-- Under the Entropy assumption, a program `p` with `ByteBound p n`, run with `fill_bytes` from a
state drawn from `statesRng n`, with the final state dropped, has the distribution of
`Result.ok <$> simulateQ unifImpl p`. -/
theorem entropy_sim {R β : Type} (rngCore : rand_core.RngCore R) (statesRng : ℕ → ProbComp R)
    (h : Entropy.Bridge.fill_bytes_assumption rngCore statesRng) (p : OracleComp FillSpec β) :
    ∀ n, ByteBound p n →
      (do let rng ← statesRng n
          pure (Prod.fst <$> (simulateQ (fillImpl rngCore.fill_bytes) p).run rng)) =ᵈ
      (Result.ok <$> simulateQ unifImpl p) := by
  induction p using OracleComp.inductionOn with
  | pure x =>
    intro n _
    simp only [simulateQ_pure, StateT.run_pure, map_pure]
    exact OracleComp.EvalDistEq.bind_const _ _
  | query_bind s k ih =>
    intro n hb
    rw [ByteBound, isQueryBound_query_bind_iff] at hb
    obtain ⟨hs, hk⟩ := hb
    -- The run, as a function of the answer of `fill_bytes` to the first query.
    let G : Result (R × Slice U8) → Result β := fun r =>
      Prod.fst <$> Aeneas.Std.bind r
        (fun q => (simulateQ (fillImpl rngCore.fill_bytes) (k q.2)).run q.1)
    have e : ∀ rng, Prod.fst <$> (simulateQ (fillImpl rngCore.fill_bytes)
        ((liftM (FillSpec.query s) : OracleComp FillSpec _) >>= k)).run rng =
          G (rngCore.fill_bytes rng s) := by
      intro rng
      simp only [G, simulateQ_bind, simulateQ_spec_query, StateT.run_bind]
      show Prod.fst <$> Aeneas.Std.bind (Aeneas.Std.bind (rngCore.fill_bytes rng s)
          fun q => Result.ok (q.2, q.1)) _ = _
      simp only [Aeneas.Std.bind_assoc, Aeneas.Std.bind_ok]
    simp only [e]
    have step := (h n s hs).bind_left (fun r => (pure (G r) : ProbComp _))
    simp only [Entropy.Crypto.fill_bytes, bind_assoc, pure_bind] at step
    refine step.trans ?_
    simp only [G, Aeneas.Std.bind_ok, simulateQ_bind, simulateQ_spec_query, unifImpl,
      bind_assoc, pure_bind, map_bind]
    exact EvalDistEq.bind_right _ fun a => ih _ _ (hk _)

/-- The Entropy assumption with the family `statesRng` implies the Oracle assumption with the
seed `statesRng n` and the budget `n`, for every `n`. -/
theorem oracle_of_entropy {R : Type} (rngCore : rand_core.RngCore R)
    (statesRng : ℕ → ProbComp R) (h : Entropy.Bridge.fill_bytes_assumption rngCore statesRng)
    (n : ℕ) : Oracle.Bridge.rand_core.RngCore.fill_bytes_assumption rngCore (statesRng n) n := by
  intro α p hp
  have h' := (entropy_sim rngCore statesRng h p n hp).map (fun r => r >>= id)
  simp only [fst_runProg]
  simpa [map_bind] using h'

/-! ## The stuck generator -/

/-- The generator whose state is one byte `x`. Its `fill_bytes` fills the buffer with copies of
`x` and keeps `x`. Its other methods fail, and `mask` does not call them. -/
def stuckRng : rand_core.RngCore U8 where
  next_u32 _ := Result.fail .panic
  next_u64 _ := Result.fail .panic
  fill_bytes x s := Result.ok (x, tapePrefix s (List.replicate s.length x))

/-- Without the final state, a run with `stuckRng` from `x`, within a budget of `n` bytes, is a
run with `tapeFill` on the tape of `n` copies of `x`. -/
theorem fst_run_stuckRng {β : Type} (p : OracleComp FillSpec β) :
    ∀ (n : ℕ) (x : U8), ByteBound p n →
      Prod.fst <$> (simulateQ (fillImpl stuckRng.fill_bytes) p).run x =
        Prod.fst <$> (simulateQ (fillImpl tapeFill) p).run (List.replicate n x) := by
  induction p using OracleComp.inductionOn with
  | pure a =>
    intro n x _
    simp [simulateQ_pure, StateT.run_pure]
  | query_bind s k ih =>
    intro n x hb
    rw [ByteBound, isQueryBound_query_bind_iff] at hb
    obtain ⟨hs, hk⟩ := hb
    have hpre : tapePrefix s (List.replicate s.length x) = tapePrefix s (List.replicate n x) := by
      refine (Slice.eq_iff _ _).mpr ?_
      simp only [tapePrefix, Slice.from_val, List.take_replicate]
      congr 1
      omega
    have hst : (fillImpl stuckRng.fill_bytes s).run x =
        Result.ok (tapePrefix s (List.replicate n x), x) := by
      simp only [fillImpl, stuckRng, StateT.run, hpre]
      exact Aeneas.Std.bind_ok _ _
    have htape : (fillImpl tapeFill s).run (List.replicate n x) =
        Result.ok (tapePrefix s (List.replicate n x), List.replicate (n - s.length) x) := by
      have hlen : s.length ≤ (List.replicate n x).length := by simpa using hs
      simp only [fillImpl, tapeFill, StateT.run, hlen, ↓reduceIte, List.drop_replicate]
      exact Aeneas.Std.bind_ok _ _
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind]
    rw [hst, htape]
    simpa using ih _ (n - s.length) x (hk _)

/-- A uniform byte, as a one-byte list, is a uniform tape of one byte. -/
theorem byte_eq_tapeSeed_one {γ : Type} (F : List U8 → ProbComp γ) :
    (do let x ← $ᵗ U8; F [x]) =ᵈ (do let t ← tapeSeed 1; F t) := by
  simp only [tapeSeed, bind_map_left]
  refine EvalDistEq.symm (((SampleableType.evalDistEq_uniformSample_vector_succ 0).bind_left
    _).trans ?_)
  simp only [bind_assoc, pure_bind]
  refine EvalDistEq.bind_right _ fun x => ?_
  have : (fun rest : List.Vector U8 0 => F (x ::ᵥ rest).val) = fun _ => F [x] := by
    funext rest
    rw [List.Vector.eq_nil rest]
    rfl
  rw [this]
  exact OracleComp.EvalDistEq.bind_const _ _

/-- With a uniform state, `stuckRng` satisfies the Oracle assumption with the budget 1. -/
theorem oracle_stuckRng :
    Oracle.Bridge.rand_core.RngCore.fill_bytes_assumption stuckRng ($ᵗ U8) 1 := by
  intro α p hp
  have e : ∀ x : U8, Prod.fst <$> runProg stuckRng.fill_bytes p x =
      Prod.fst <$> runProg tapeFill p [x] := fun x => by
    rw [fst_runProg, fst_runProg, fst_run_stuckRng p 1 x hp]
    rfl
  simp only [e]
  exact (byte_eq_tapeSeed_one fun t => pure (Prod.fst <$> runProg tapeFill p t)).trans
    (idealRng_tape 1 p hp)

/-- `stuckRng` satisfies the Entropy assumption for no family: the state after a call for one
byte is the returned byte, but the assumption makes the returned byte independent of the
state. -/
theorem not_entropy_stuckRng (statesRng : ℕ → ProbComp U8) :
    ¬ Entropy.Bridge.fill_bytes_assumption stuckRng statesRng := by
  intro h
  have hsupp := support_eq_of_evalDistEq (h 1 padBuf (by rw [padBuf_length]))
  obtain ⟨rng, hrng⟩ := support_nonempty (statesRng (1 - padBuf.length))
  -- A byte other than `rng`.
  obtain ⟨y, hy⟩ : ∃ y : U8, y ≠ rng := by
    by_cases h0 : rng = 0#u8
    · exact ⟨1#u8, by rw [h0]; decide⟩
    · exact ⟨0#u8, Ne.symm h0⟩
  let bytes : List.Vector U8 padBuf.length := ⟨[y], by rw [padBuf_length]; rfl⟩
  have hmem : Result.ok (rng, sliceOfVector padBuf bytes) ∈
      support (do
        let (n', filled) ← Entropy.Crypto.fill_bytes 1 padBuf
        let stateRng ← statesRng n'
        pure (Result.ok (stateRng, filled)) : ProbComp _) := by
    simp only [Entropy.Crypto.fill_bytes, bind_assoc, pure_bind, mem_support_bind_iff,
      mem_support_pure_iff]
    exact ⟨bytes, mem_support_uniformSample _, rng, hrng, rfl⟩
  rw [← hsupp] at hmem
  simp only [mem_support_bind_iff, mem_support_pure_iff, stuckRng, Result.ok.injEq,
    Prod.mk.injEq] at hmem
  obtain ⟨rng0, -, hrng0, hb⟩ := hmem
  have hv := congrArg (fun s : Slice U8 => s.val) hb
  simp only [tapePrefix, Slice.from_val, padBuf_length] at hv
  rw [sliceOfVector_val] at hv
  subst hrng0
  exact hy (by simpa [bytes] using hv)

/-- Two calls of `mask` on `stuckRng` from `x` use the pad `x` twice. -/
theorem mask_twice_stuckRng (x v : U8) (v' : U8 × U8 → U8) :
    Aeneas.Std.bind (mask stuckRng x v) (fun q =>
      Aeneas.Std.bind (mask stuckRng q.2 (v' q.1)) fun r => Result.ok ((q.1, r.1), r.2)) =
    Result.ok (((x, v ^^^ x), (x, v' (x, v ^^^ x) ^^^ x)), x) := by
  have hb : (tapePrefix padBuf (List.replicate padBuf.length x)).val = [x] := by
    simp [tapePrefix, Slice.from_val, padBuf_length]
  have hm : ∀ w, mask stuckRng x w = Result.ok ((x, w ^^^ x), x) := fun w =>
    mask_spec stuckRng x x w x _ rfl hb
  simp only [hm, Aeneas.Std.bind_ok]

/-- On `stuckRng` with a uniform state, two calls of `mask` on `0` do not have the distribution
of two independent calls of `Crypto.mask 0`: the pads `0` and `1` never occur together. -/
theorem not_mask_twice_stuckRng :
    ¬ ((do let rng ← $ᵗ U8
           pure (Prod.fst <$> Aeneas.Std.bind (mask stuckRng rng 0#u8) fun q =>
             Aeneas.Std.bind (mask stuckRng q.2 0#u8) fun r =>
               Result.ok ((q.1, r.1), r.2))) =ᵈ
       (do let y ← Oracle.Crypto.mask 0#u8
           let y' ← Oracle.Crypto.mask 0#u8
           pure (Result.ok (y, y')))) := by
  intro h
  have hmask : ∀ x : U8, (x, 0#u8 ^^^ x) ∈ support (Oracle.Crypto.mask 0#u8) := fun x => by
    simp only [Oracle.Crypto.mask, mem_support_bind_iff, mem_support_pure_iff]
    exact ⟨x, mem_support_uniformSample _, rfl⟩
  have hmem : Result.ok ((0#u8, 0#u8 ^^^ 0#u8), (1#u8, 0#u8 ^^^ 1#u8)) ∈
      support (do let y ← Oracle.Crypto.mask 0#u8
                  let y' ← Oracle.Crypto.mask 0#u8
                  pure (Result.ok (y, y')) : ProbComp _) := by
    simp only [mem_support_bind_iff, mem_support_pure_iff]
    exact ⟨_, hmask 0#u8, _, hmask 1#u8, rfl⟩
  have htwice := fun x => mask_twice_stuckRng x 0#u8 fun _ => 0#u8
  rw [← support_eq_of_evalDistEq h] at hmem
  simp only [mem_support_bind_iff, mem_support_pure_iff, htwice, resultMapOk,
    Result.ok.injEq, Prod.mk.injEq] at hmem
  obtain ⟨x, -, ⟨h0, -⟩, h1, -⟩ := hmem
  exact absurd (h0.trans h1.symm) (by decide)

/-- `stuckRng` with a uniform state does not satisfy the Oracle assumption with the budget 2. -/
theorem not_oracle_stuckRng_two :
    ¬ Oracle.Bridge.rand_core.RngCore.fill_bytes_assumption stuckRng ($ᵗ U8) 2 := fun h =>
  not_mask_twice_stuckRng (Oracle.Bridge.mask_twice_bridge stuckRng _ h 0#u8 fun _ => 0#u8)

end byte_mask.Strength

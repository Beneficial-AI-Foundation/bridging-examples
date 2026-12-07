import BridgingExamples.MaskPair.Oracle.Bridge
import BridgingExamples.MaskPair.Entropy.Bridge

/-!
# The Entropy and Oracle assumptions on `fill_bytes`

The Entropy assumption is the stronger one. If `rngCore` satisfies the Entropy assumption with the
family `statesRng`, then it satisfies the Oracle assumption with the seed `statesRng n` and the
budget `n`, for every `n` (`oracle_of_entropy`).

The converse is false. The stuck generator `stuckRng` has one byte of state. Its `fill_bytes`
fills the buffer with copies of the state and keeps the state. With a uniform state:

* it satisfies the Oracle assumption with the budget 1 (`oracle_stuckRng`);
* it satisfies the Entropy assumption for no family (`not_entropy_stuckRng`).

`stuckRng` also shows that the Oracle budget matters. The two calls of `mask` in `mask_pair` use
the same pad on it (`mask_pair_stuckRng`). With a uniform state and the inputs `0` and `0`,
`mask_pair` with the final state dropped does not have the distribution of
`Result.ok <$> Crypto.mask_pair 0 0` (`not_mask_pair_stuckRng`). So the Oracle assumption with the
budget 2 is false (`not_oracle_stuckRng_two`).
-/

namespace mask_pair.Strength

open Aeneas Aeneas.Std BridgingExamples BridgingExamples.Oracle OracleSpec OracleComp
open mask_pair.Spec (padBuf padBuf_length mask_eq_map maskOut padOf mask_pair_eq)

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
    (n : ℕ) : Oracle.Bridge.rand_core.RngCore.fill_bytes_assumption rngCore (statesRng n) n :=
  idealRng_of_sim _ _ n fun p hp => entropy_sim rngCore statesRng h p n hp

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
      simp only [tapePrefix, Slice.from_val, List.take_replicate, min_self, min_eq_left hs]
    have hst : (fillImpl stuckRng.fill_bytes s).run x =
        Result.ok (tapePrefix s (List.replicate n x), x) := by
      simp only [fillImpl, stuckRng, StateT.run, hpre]
      exact Aeneas.Std.bind_ok _ _
    rw [run_tapeFill_query_bind s k _ (by simpa using hs), List.drop_replicate,
      simulateQ_bind, simulateQ_spec_query, StateT.run_bind, hst]
    simpa using ih _ (n - s.length) x (hk _)

/-- A uniform byte, as a one-byte list, is a uniform tape of one byte. -/
theorem byte_eq_tapeSeed_one {γ : Type} (F : List U8 → ProbComp γ) :
    (do let x ← $ᵗ U8; F [x]) =ᵈ (do let t ← tapeSeed 1; F t) := by
  have h := (SampleableType.map_uniformSample_evalDistEq_of_bijective
    vectorHead_bijective).bind_left (fun x => F [x])
  simp only [tapeSeed, bind_map_left] at h ⊢
  exact h.symm.trans (EvalDistEq.bind_right _ fun v =>
    (List.Vector.toList_singleton v).symm ▸ EvalDistEq.rfl)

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

/-- `stuckRng` satisfies the Entropy assumption for no family `statesRng`. -/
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

/-- `mask` on `stuckRng` from `x` uses the pad `x` and keeps the state `x`. -/
theorem mask_stuckRng (x w : U8) : mask stuckRng x w = Result.ok ((x, w ^^^ x), x) := by
  have hb : (tapePrefix padBuf (List.replicate padBuf.length x)).val = [x] := by
    simp [tapePrefix, Slice.from_val, padBuf_length]
  rw [mask_eq_map]
  simp [stuckRng, maskOut, padOf, hb]

/-- `mask_pair` on `stuckRng` from `x` uses the pad `x` twice. -/
theorem mask_pair_stuckRng (x v1 v2 : U8) :
    mask_pair stuckRng x v1 v2 = Result.ok (((x, v1 ^^^ x), (x, v2 ^^^ (v1 ^^^ x) ^^^ x)), x) := by
  simp only [mask_pair_eq, mask_stuckRng, Aeneas.Std.bind_ok]

/-- On `stuckRng` with a uniform state, `mask_pair` on `0` and `0`, with the final state dropped,
does not have the distribution of `Result.ok <$> Crypto.mask_pair 0 0`. -/
theorem not_mask_pair_stuckRng :
    ¬ ((do let rng ← $ᵗ U8
           pure (Prod.fst <$> mask_pair stuckRng rng 0#u8 0#u8)) =ᵈ
       (do let y ← Oracle.Crypto.mask_pair 0#u8 0#u8
           pure (Result.ok y))) := by
  intro h
  have hmask : ∀ x v : U8, (x, v ^^^ x) ∈ support (Oracle.Crypto.mask v) := fun x v => by
    simp only [Oracle.Crypto.mask, mem_support_bind_iff, mem_support_pure_iff]
    exact ⟨x, mem_support_uniformSample _, rfl⟩
  have hmem : Result.ok ((0#u8, 0#u8 ^^^ 0#u8), (1#u8, (0#u8 ^^^ (0#u8 ^^^ 0#u8)) ^^^ 1#u8)) ∈
      support (do let y ← Oracle.Crypto.mask_pair 0#u8 0#u8
                  pure (Result.ok y) : ProbComp _) := by
    simp only [Oracle.Crypto.mask_pair, bind_assoc, pure_bind, mem_support_bind_iff,
      mem_support_pure_iff]
    exact ⟨_, hmask 0#u8 0#u8, _, hmask 1#u8 _, rfl⟩
  rw [← support_eq_of_evalDistEq h] at hmem
  simp only [mem_support_bind_iff, mem_support_pure_iff, mask_pair_stuckRng, resultMapOk,
    Result.ok.injEq, Prod.mk.injEq] at hmem
  obtain ⟨x, -, ⟨h0, -⟩, h1, -⟩ := hmem
  exact absurd (h0.trans h1.symm) (by decide)

/-- `stuckRng` with a uniform state does not satisfy the Oracle assumption with the budget 2. -/
theorem not_oracle_stuckRng_two :
    ¬ Oracle.Bridge.rand_core.RngCore.fill_bytes_assumption stuckRng ($ᵗ U8) 2 := fun h =>
  not_mask_pair_stuckRng (Oracle.Bridge.mask_pair_bridge stuckRng _ h 0#u8 0#u8)

end mask_pair.Strength

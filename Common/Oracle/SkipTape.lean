import Common.Oracle.Tape

/-!
# A tape reader that skips bytes

`skipTapeFill skip` answers the query `s` with `tapePrefix s tape`, as `tapeFill` does, but it
consumes `skip s.length` bytes. The bytes after the answer and before the next answer are lost. `tapeFill` is the case `skip = id`. The copy of `rand_core`'s
`BlockRng::fill_bytes` in `BridgingExamples/BlockRng` reads its key stream in this way with
`skip = roundUp4`, if its `generate` is `ok (g c)` for a function `g` of the core state `c`
(`block_rng.Bridge.skipTapeSim_blockRng`).

If `k ≤ skip k` for all `k`, then a uniform tape of `n` bytes, read by `skipTapeFill skip`,
answers every program whose queries cost at most `n` bytes in total, with the cost
`skip s.length` for the query `s`, as `unifImpl` does (`skipTape_ideal`).
-/

namespace BridgingExamples.Oracle

open Aeneas Aeneas.Std OracleSpec OracleComp

/-- `SkipByteBound skip p n`: on every path, the queries of `p` cost at most `n` bytes in total,
where the query `s` costs `skip s.length` bytes. `ByteBound p n` is
`SkipByteBound id p n`. -/
def SkipByteBound {α : Type} (skip : ℕ → ℕ) (p : OracleComp FillSpec α) (n : ℕ) : Prop :=
  p.IsQueryBound n (fun s b => skip s.length ≤ b) (fun s b => b - skip s.length)

/-- The generator whose state is the unread tape. If the tape has at least `skip s.length` bytes,
then it answers the query `s` with `tapePrefix s tape` and drops the first `skip s.length` bytes
of the tape. Otherwise it fails. -/
def skipTapeFill (skip : ℕ → ℕ) : Fill (List U8) := fun tape s =>
  if skip s.length ≤ tape.length then Result.ok (tape.drop (skip s.length), tapePrefix s tape)
  else Result.fail .panic

/-- `skipTapeFill id` is `tapeFill`. -/
theorem skipTapeFill_id : skipTapeFill id = tapeFill := rfl

/-- The prefix of a tape is the prefix of its first part if the first part is long enough. -/
theorem tapePrefix_append (s : Slice U8) (a b : List U8) (h : s.length ≤ a.length) :
    tapePrefix s (a ++ b) = tapePrefix s a :=
  (Slice.eq_iff _ _).mpr (by simp only [tapePrefix, Slice.from_val, List.take_append_of_le_length h])

/-- The prefix of a tape that starts with a vector of length `s.length` is that vector. -/
theorem tapePrefix_vector_append (s : Slice U8) (a : List.Vector U8 s.length) (b : List U8) :
    tapePrefix s (a.val ++ b) = sliceOfVector s a := by
  refine (Slice.eq_iff _ _).mpr ?_
  rw [tapePrefix, Slice.from_val, sliceOfVector_val]
  exact List.take_left' a.property

/-- If the tape has at least `skip s.length` bytes, then `skipTapeFill skip` answers the query `s`
with the prefix of the tape, and the program continues on the tape without its first
`skip s.length` bytes. -/
theorem run_skipTapeFill_query_bind {β : Type} (skip : ℕ → ℕ) (s : Slice U8)
    (k : Slice U8 → OracleComp FillSpec β) (tape : List U8) (h : skip s.length ≤ tape.length) :
    (simulateQ (fillImpl (skipTapeFill skip))
        ((liftM (FillSpec.query s) : OracleComp FillSpec _) >>= k)).run tape =
      (simulateQ (fillImpl (skipTapeFill skip)) (k (tapePrefix s tape))).run
        (tape.drop (skip s.length)) := by
  have hq : (fillImpl (skipTapeFill skip) s).run tape =
      Result.ok (tapePrefix s tape, tape.drop (skip s.length)) := by
    simp only [fillImpl, skipTapeFill, StateT.run, h, ↓reduceIte]
    exact Aeneas.Std.bind_ok _ _
  simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, hq]
  exact Aeneas.Std.bind_ok _ _

/-- If `skip k ≥ k` for all `k` and `SkipByteBound skip p n`, then `p` run with
`skipTapeFill skip` on a uniform tape of `n` bytes, with the final tape dropped, has the
distribution of `Result.ok <$> simulateQ unifImpl p`. -/
theorem skipTape_sim {β : Type} (skip : ℕ → ℕ) (hskip : ∀ k, k ≤ skip k)
    (p : OracleComp FillSpec β) :
    ∀ n, SkipByteBound skip p n →
      (do let v ← $ᵗ (List.Vector U8 n)
          pure (Prod.fst <$> (simulateQ (fillImpl (skipTapeFill skip)) p).run v.val)) =ᵈ
      (Result.ok <$> simulateQ unifImpl p) := by
  induction p using OracleComp.inductionOn with
  | pure x =>
    intro n _
    simp only [simulateQ_pure, StateT.run_pure, map_pure]
    exact OracleComp.EvalDistEq.bind_const _ _
  | query_bind s k ih =>
    intro n hb
    rw [SkipByteBound, isQueryBound_query_bind_iff] at hb
    obtain ⟨hs, hk⟩ := hb
    set m := skip s.length with hm
    -- The answer of the query, and the run of the continuation on the rest of the tape.
    let F : Slice U8 → List U8 → Result β := fun u t =>
      Prod.fst <$> (simulateQ (fillImpl (skipTapeFill skip)) (k u)).run t
    have e : ∀ v : List.Vector U8 n,
        Prod.fst <$> (simulateQ (fillImpl (skipTapeFill skip))
            ((liftM (FillSpec.query s) : OracleComp FillSpec _) >>= k)).run v.val =
          F (tapePrefix s v.val) (v.val.drop m) := fun v =>
      congrArg _ (run_skipTapeFill_query_bind skip s k v.val (by rw [v.property]; exact hs))
    simp only [e]
    -- Split the tape into the `m` bytes that the query consumes and the rest.
    refine (uniformVector_split m n hs
      (fun l => pure (F (tapePrefix s l) (l.drop m)))).trans ?_
    have e1 : ∀ (a : List.Vector U8 m) (b : List U8),
        tapePrefix s (a.val ++ b) = tapePrefix s a.val ∧ (a.val ++ b).drop m = b := fun a b =>
      ⟨tapePrefix_append s a.val b (by rw [a.property]; exact hskip _),
        List.drop_left' a.property⟩
    simp only [e1]
    -- Split the consumed bytes into the answer and the skipped bytes.
    refine (uniformVector_split s.length m (hskip _)
      (fun l => do
        let b ← $ᵗ (List.Vector U8 (n - m))
        pure (F (tapePrefix s l) b.val))).trans ?_
    simp only [tapePrefix_vector_append]
    refine EvalDistEq.trans (EvalDistEq.bind_right _ fun a =>
      OracleComp.EvalDistEq.bind_const _ _) ?_
    simp only [simulateQ_bind, simulateQ_spec_query, unifImpl, bind_assoc, pure_bind, map_bind]
    exact EvalDistEq.bind_right _ fun a => ih _ _ (hk _)

/-- `runProg` with the final state dropped is the run of the simulation, with the final state
dropped, followed by the result of the program. -/
theorem fst_runProg_eq_bind {R α : Type} (fill : Fill R) (p : OracleComp FillSpec (Result α))
    (rng : R) :
    Prod.fst <$> runProg fill p rng =
      (Prod.fst <$> (simulateQ (fillImpl fill) p).run rng) >>= id := by
  have hok : ∀ {γ : Type} (x : γ), Result.ok x = pure x := fun _ => rfl
  have hbind : ∀ {γ δ : Type} (x : Result γ) (f : γ → Result δ),
      Aeneas.Std.bind x f = x >>= f := fun _ _ => rfl
  simp only [runProg, hok, hbind, map_bind, bind_map_left, map_pure, bind_pure, uncurry, id]

/-- If `k ≤ skip k` for all `k`, then a uniform tape of `n` bytes, read by `skipTapeFill skip`,
answers every program `p` with `SkipByteBound skip p n` as `unifImpl` does, with the final tape
dropped. -/
theorem skipTape_ideal (skip : ℕ → ℕ) (hskip : ∀ k, k ≤ skip k) (n : ℕ) {α : Type}
    (p : OracleComp FillSpec (Result α)) (hp : SkipByteBound skip p n) :
    (do let rng ← tapeSeed n
        pure (Prod.fst <$> runProg (skipTapeFill skip) p rng)) =ᵈ
    simulateQ unifImpl p := by
  have e := fst_runProg_eq_bind (skipTapeFill skip) p
  have h := (skipTape_sim skip hskip p n hp).map (fun r => r >>= id)
  simp only [tapeSeed, e, bind_map_left]
  simpa [map_bind] using h

/-- `k` rounded up to a multiple of 4. `rand_core`'s `BlockRng::fill_bytes` consumes this number
of key stream bytes for a request of `k` bytes. -/
def roundUp4 (k : ℕ) : ℕ := (k + 3) / 4 * 4

theorem le_roundUp4 (k : ℕ) : k ≤ roundUp4 k := by
  unfold roundUp4
  omega

end BridgingExamples.Oracle

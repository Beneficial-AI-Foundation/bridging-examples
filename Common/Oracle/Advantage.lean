import Common.Oracle.Tape
import VCVio.CryptoFoundations.PRG
import VCVio.EvalDist.DiscreteTVDist

/-!
# Generator advantage

`IdealRng` asks that a generator is exactly uniform. No generator that expands a short seed can
satisfy it. This file states weaker conditions that real generators can satisfy.

* `rngAdvantage fill seed p T` is the advantage of the test `T` that sees the result of the
  oracle program `p`, run once with the generator and once with uniform bytes. A bridge with this
  measure is a theorem without a premise on the generator: it says that the advantage against
  the Rust code is the advantage of one explicit distinguisher against the generator.
* `StatRng fill seed n ε`: the statistical distance between the two runs is at most `ε` for
  every program within the budget `n`. It bounds every advantage by `ε`
  (`rngAdvantage_le_of_statRng`). Like `IdealRng`, it fails for seed expansion.
* `TapeSim fill rel`: the generator reads a tape, as `tapeFill` does, and `rel` relates its
  states to the unread part of the tape. If the generator starts from a state that `rel` relates
  to the output of a seed expansion `G`, then its advantage is VCVio's `prgAdvantage` of `G` against
  an explicit adversary (`rngAdvantage_eq_prgAdvantage`).
-/

namespace BridgingExamples.Oracle

open Aeneas Aeneas.Std OracleSpec OracleComp ENNReal

/-- The real experiment: sample a state from `seed`, run `p` with `fill`, drop the final state,
and give the result to `T`. -/
def rngReal {R α : Type} (fill : Fill R) (seed : ProbComp R) (p : OracleComp FillSpec (Result α))
    (T : Result α → ProbComp Bool) : ProbComp Bool := do
  let rng ← seed
  T (Prod.fst <$> runProg fill p rng)

/-- The ideal experiment: run `p` with uniform bytes and give the result to `T`. -/
def rngIdeal {α : Type} (p : OracleComp FillSpec (Result α)) (T : Result α → ProbComp Bool) :
    ProbComp Bool := do
  let r ← simulateQ unifImpl p
  T r

/-- The advantage of the test `T` on the program `p`: the distance between the probabilities that
`T` returns `true` in `rngReal` and in `rngIdeal`. The pair of `p` and `T` is the distinguisher.
`p` is the part that calls the generator, and `T` is any probabilistic test of its result. -/
noncomputable def rngAdvantage {R α : Type} (fill : Fill R) (seed : ProbComp R)
    (p : OracleComp FillSpec (Result α)) (T : Result α → ProbComp Bool) : ℝ≥0∞ :=
  𝒟[rngReal fill seed p T].boolDist 𝒟[rngIdeal p T]

/-- Under `IdealRng fill seed n`, every distinguisher within the budget `n` has advantage zero. -/
theorem rngAdvantage_eq_zero_of_idealRng {R α : Type} {fill : Fill R} {seed : ProbComp R} {n : ℕ}
    (h : IdealRng fill seed n) (p : OracleComp FillSpec (Result α)) (hp : ByteBound p n)
    (T : Result α → ProbComp Bool) : rngAdvantage fill seed p T = 0 := by
  have e : rngReal fill seed p T =ᵈ rngIdeal p T := by
    have := (h p hp).bind_left T
    simpa [rngReal, rngIdeal, bind_assoc] using this
  rw [rngAdvantage, e.evalDist_eq]
  exact MeasureTheory.Measure.boolDist_self _

/-! ## Statistical distance -/

/-- `StatRng fill seed n ε`: for every oracle program `p` with `ByteBound p n`, the run of `p` with
`fill` from a state sampled by `seed`, with the final state dropped, is at statistical distance
at most `ε` from the run of `p` with `unifImpl`. `IdealRng fill seed n` is the case `ε = 0`.

The condition has the limit of `IdealRng`. If the support of `seed` has `N` states, then the
program that asks for `n` bytes and returns them is at distance at least `1 - N / 256 ^ n`. So a
generator that expands a seed of `k` bytes satisfies the condition only with `ε` close to `1`
for budgets above `k`. This is not proved in Lean. -/
def StatRng {R : Type} (fill : Fill R) (seed : ProbComp R) (n : ℕ) (ε : ℝ) : Prop :=
  ∀ {α : Type} (p : OracleComp FillSpec (Result α)), ByteBound p n →
    discreteTVDist
      (do let rng ← seed
          pure (Prod.fst <$> runProg fill p rng))
      (simulateQ unifImpl p) ≤ ε

/-- A test cannot tell two computations apart better than their statistical distance. -/
theorem boolDist_bind_le_discreteTVDist {β : Type} (mx my : ProbComp β) (T : β → ProbComp Bool) :
    𝒟[mx >>= T].boolDist 𝒟[my >>= T] ≤ ENNReal.ofReal (discreteTVDist mx my) := by
  rw [ofReal_discreteTVDist_eq]
  let : MeasurableSpace β := ⊤
  calc 𝒟[mx >>= T].boolDist 𝒟[my >>= T]
      ≤ measureETVDist (mx >>= T) (my >>= T) :=
        measure_absDiff_apply_le_measureETVDist _ _ (measurableSet_singleton true)
    _ ≤ measureETVDist mx my := measureETVDist_bind_le _ _ _ (fun _ _ => trivial)

/-- Under `StatRng fill seed n ε`, every distinguisher within the budget `n` has advantage at most
`ε`. -/
theorem rngAdvantage_le_of_statRng {R α : Type} {fill : Fill R} {seed : ProbComp R} {n : ℕ}
    {ε : ℝ} (h : StatRng fill seed n ε) (p : OracleComp FillSpec (Result α)) (hp : ByteBound p n)
    (T : Result α → ProbComp Bool) : rngAdvantage fill seed p T ≤ ENNReal.ofReal ε := by
  have e : rngReal fill seed p T =
      (do let rng ← seed
          pure (Prod.fst <$> runProg fill p rng)) >>= T := by
    simp [rngReal]
  rw [rngAdvantage, e, rngIdeal]
  exact (boolDist_bind_le_discreteTVDist _ _ T).trans (ENNReal.ofReal_le_ofReal (h p hp))

/-! ## Generators that read a tape -/

/-- `TapeSim fill rel`: `fill` reads a tape. If `rel rng tape` holds and the query `s` asks for at
most `tape.length` bytes, then `fill rng s` succeeds, answers with the first `s.length` bytes of
`tape`, and returns a state that `rel` relates to the rest of `tape`.

The condition is deterministic. A stream cipher in counter mode, such as ChaCha20 in
`rand_chacha`, satisfies it with `rel rng tape` meaning that `tape` is the unread part of the
key stream of `rng`. `tapeFill` satisfies it with `rel` the equality
(`tapeSim_tapeFill`). -/
def TapeSim {R : Type} (fill : Fill R) (rel : R → List U8 → Prop) : Prop :=
  ∀ (rng : R) (tape : List U8) (s : Slice U8), rel rng tape → s.length ≤ tape.length →
    ∃ rng', fill rng s = Result.ok (rng', tapePrefix s tape) ∧ rel rng' (tape.drop s.length)

theorem tapeSim_tapeFill : TapeSim tapeFill Eq := by
  rintro rng tape s rfl h
  exact ⟨_, by simp [tapeFill, h], rfl⟩

/-- Under `TapeSim fill rel`, a program within the budget `n`, run with `fill` from a state
related to a tape of at least `n` bytes, has the result of the same program run with
`tapeFill` on that tape. The final states are related by `rel`. -/
theorem run_of_tapeSim {R β : Type} {fill : Fill R} {rel : R → List U8 → Prop}
    (h : TapeSim fill rel) (p : OracleComp FillSpec β) :
    ∀ (n : ℕ) (tape : List U8) (rng : R), ByteBound p n → n ≤ tape.length → rel rng tape →
      ∃ (b : β) (rng' : R) (tape' : List U8),
        (simulateQ (fillImpl tapeFill) p).run tape = Result.ok (b, tape') ∧
        (simulateQ (fillImpl fill) p).run rng = Result.ok (b, rng') ∧ rel rng' tape' := by
  induction p using OracleComp.inductionOn with
  | pure x =>
    intro n tape rng _ _ hr
    exact ⟨x, rng, tape, rfl, rfl, hr⟩
  | query_bind s k ih =>
    intro n tape rng hb hn hr
    rw [ByteBound, isQueryBound_query_bind_iff] at hb
    obtain ⟨hs, hk⟩ := hb
    obtain ⟨rng1, hfill, hr1⟩ := h rng tape s hr (le_trans hs hn)
    obtain ⟨b, rng', tape', ht, hf, hr'⟩ :=
      ih (tapePrefix s tape) (n - s.length) (tape.drop s.length) rng1 (hk _)
        (by rw [List.length_drop]; omega) hr1
    refine ⟨b, rng', tape', ?_, ?_, hr'⟩
    · rw [run_tapeFill_query_bind s k tape (le_trans hs hn)]
      exact ht
    · have hq : (fillImpl fill s).run rng = Result.ok (tapePrefix s tape, rng1) := by
        simp only [fillImpl, StateT.run, hfill]
        exact Aeneas.Std.bind_ok _ _
      simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, hq]
      exact (Aeneas.Std.bind_ok _ _).trans hf

/-- `runProg` with the final state dropped, as a function of the run of the simulation. -/
theorem fst_runProg_eq {R α : Type} (fill : Fill R) (p : OracleComp FillSpec (Result α)) (rng : R)
    (b : Result α) (rng' : R) (hrun : (simulateQ (fillImpl fill) p).run rng = Result.ok (b, rng')) :
    Prod.fst <$> runProg fill p rng = b := by
  simp only [runProg, hrun]
  show Prod.fst <$> (Aeneas.Std.bind (Result.ok (b, rng')) fun q =>
    Aeneas.Std.bind q.1 fun a => Result.ok (a, q.2)) = b
  rw [Aeneas.Std.bind_ok]
  have hok : ∀ {γ : Type} (x : γ), Result.ok x = pure x := fun _ => rfl
  have hbind : ∀ {γ δ : Type} (x : Result γ) (f : γ → Result δ),
      Aeneas.Std.bind x f = x >>= f := fun _ _ => rfl
  simp only [hok, hbind, map_bind, map_pure, bind_pure]

/-- The reduction to PRG security. Let `fill` read a tape (`TapeSim fill rel`), and let the
generator start from `init s` for a uniform seed `s`, where `init s` is related to the output
`G s` of a seed expansion of `n` bytes. Then the advantage of a distinguisher within the budget
`n` is the advantage of an explicit adversary against `G` as a VCVio `PRGScheme`. The adversary
runs `p` with `tapeFill` on the `n` bytes it receives and gives the result to `T`. -/
theorem rngAdvantage_eq_prgAdvantage {R S α : Type} [SampleableType S] {fill : Fill R}
    {rel : R → List U8 → Prop} (h : TapeSim fill rel) {n : ℕ} (init : S → R)
    (G : S → List.Vector U8 n) (hinit : ∀ s, rel (init s) (G s).val)
    (p : OracleComp FillSpec (Result α)) (hp : ByteBound p n) (T : Result α → ProbComp Bool) :
    rngAdvantage fill (init <$> ($ᵗ S)) p T =
      PRGScheme.prgAdvantage ⟨G⟩ (fun v => T (Prod.fst <$> runProg tapeFill p v.val)) := by
  have hreal : rngReal fill (init <$> ($ᵗ S)) p T =
      PRGScheme.prgRealExperiment ⟨G⟩ (fun v => T (Prod.fst <$> runProg tapeFill p v.val)) := by
    simp only [rngReal, PRGScheme.prgRealExperiment, bind_map_left]
    congr 1
    funext s
    obtain ⟨b, rng', tape', ht, hf, -⟩ := run_of_tapeSim h p n (G s).val (init s) hp
      (by rw [(G s).property]) (hinit s)
    rw [fst_runProg_eq _ _ _ _ _ hf, fst_runProg_eq _ _ _ _ _ ht]
  have hideal : rngIdeal p T =ᵈ
      PRGScheme.prgIdealExperiment (fun v : List.Vector U8 n => T (Prod.fst <$> runProg tapeFill p v.val)) := by
    have := ((idealRng_tape n p hp).bind_left T).symm
    simpa [rngIdeal, PRGScheme.prgIdealExperiment, tapeSeed, bind_assoc] using this
  rw [rngAdvantage, PRGScheme.prgAdvantage, hreal, hideal.evalDist_eq]

end BridgingExamples.Oracle

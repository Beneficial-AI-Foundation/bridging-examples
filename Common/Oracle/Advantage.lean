import Common.Oracle.SkipTape
import VCVio.CryptoFoundations.PRG
import VCVio.EvalDist.DiscreteTVDist

/-!
# Generator advantage

`IdealRng` asks that a generator is exactly uniform. A generator whose initial state is the
image of a uniform seed of `k` bytes does not satisfy it for a budget above `k` bytes. This file
states weaker conditions.

* `rngAdvantage fill seed p T` is the advantage of the test `T` that sees the result of the
  oracle program `p`, run once with the generator and once with uniform bytes.
* `StatRng fill seed n ε`: for every program within the budget `n`, the statistical distance
  between the two runs is at most `ε`. It bounds every advantage by `ε`
  (`rngAdvantage_le_of_statRng`). If the support of `seed` is in a set `A` of states, then
  `1 ≤ A.card / 256 ^ n + ε` (`statRng_lower_bound`).
* `CompRng fill seed n C ε`: every distinguisher in the class `C` within the budget `n` has
  advantage at most `ε`. `IdealRng` and `StatRng` imply it.
* `SkipTapeSim fill rel skip`: `fill` reads a tape, as `skipTapeFill skip` does, and `rel`
  relates its states to the unread part of the tape. `TapeSim` is the case `skip = id`. If
  `k ≤ skip k` for all `k` and the generator starts from a state that `rel` relates to the output
  of a seed expansion `G`, then its advantage is VCVio's `prgAdvantage` of `G` against an
  explicit adversary (`rngAdvantage_eq_prgAdvantage_skip`).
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

/-- The buffer of `n` zero bytes. -/
def zeroBuf (n : ℕ) (hn : n ≤ Usize.max) : Slice U8 :=
  Slice.from (List.replicate n 0#u8) (by simpa using hn)

theorem zeroBuf_length (n : ℕ) (hn : n ≤ Usize.max) : (zeroBuf n hn).length = n := by
  simp [zeroBuf, Slice.length]

/-- The program that asks for the bytes of `buf` in one query and returns them. -/
def readAll (buf : Slice U8) : OracleComp FillSpec (Result (List U8)) := do
  let b ← (liftM (FillSpec.query buf) : OracleComp FillSpec _)
  return Result.ok b.val

/-- Let:
* `fill` be a generator method with state type `R`, and `seed` a distribution on `R`;
* `A` be a finite set of states that contains the support of `seed`;
* `n ≤ Usize.max` be a byte budget.

Theorem: if `StatRng fill seed n ε`, then `1 ≤ A.card / 256 ^ n + ε`.

The witness is `readAll` on `n` bytes. Run with the generator, its result is a function of the
state, so it takes at most `A.card` values. Run with `unifImpl`, it takes each of the `256 ^ n`
byte lists of length `n` with probability `1 / 256 ^ n`. -/
theorem statRng_lower_bound {R : Type} {fill : Fill R} {seed : ProbComp R} {n : ℕ}
    {ε : ℝ} (h : StatRng fill seed n ε) (hn : n ≤ Usize.max) (A : Finset R)
    (hA : ∀ rng ∈ support seed, rng ∈ A) :
    1 ≤ (A.card : ℝ≥0∞) / 256 ^ n + ENNReal.ofReal ε := by
  classical
  let : Fintype U8 := Fintype.ofEquiv _ byteEquiv.symm
  set buf := zeroBuf n hn
  have hlen : buf.length = n := zeroBuf_length n hn
  have hb : ByteBound (readAll buf) n := by simp [ByteBound, readAll, hlen]
  set f : R → Result (List U8) := fun rng => Prod.fst <$> runProg fill (readAll buf) rng
  set S : Finset (Result (List U8)) := A.image f
  have hreal : Pr{let x ← (do let rng ← seed; pure (f rng))}[x ∈ S] = 1 :=
    prEvent_eq_one_of_forall_mem_support _ _ fun x hx => by
      simp only [support_bind, support_pure, Set.mem_iUnion, Set.mem_singleton_iff] at hx
      obtain ⟨rng, hrng, rfl⟩ := hx
      exact Finset.mem_image_of_mem f (hA rng hrng)
  have hideal_eq : simulateQ unifImpl (readAll buf) =
      (fun v : List.Vector U8 buf.length => Result.ok v.val) <$> ($ᵗ (List.Vector U8 buf.length)) := by
    simp [readAll, unifImpl, map_eq_bind_pure_comp]
    rfl
  have hinj : Function.Injective
      (fun v : List.Vector U8 buf.length => (Result.ok v.val : Result (List U8))) := by
    intro v w e
    exact Subtype.ext (by simpa using e)
  have hideal : Pr{let x ← simulateQ unifImpl (readAll buf)}[x ∈ S] ≤
      (A.card : ℝ≥0∞) / 256 ^ n := by
    rw [hideal_eq]
    rw [show Pr{let x ← (fun v : List.Vector U8 buf.length => (Result.ok v.val : Result (List U8)))
          <$> ($ᵗ (List.Vector U8 buf.length))}[x ∈ S] =
        Pr{let v ← $ᵗ (List.Vector U8 buf.length)}[(Result.ok v.val : Result (List U8)) ∈ S]
      from prEvent_map _ _ _]
    rw [SampleableType.prEvent_uniformSample]
    have hcard : Fintype.card (List.Vector U8 buf.length) = 256 ^ n := by
      rw [card_vector, hlen, Fintype.ofEquiv_card, Fintype.card_fin]
    have hle : (Finset.univ.filter fun v : List.Vector U8 buf.length =>
        (Result.ok v.val : Result (List U8)) ∈ S).card ≤ A.card :=
      calc _ ≤ S.card := Finset.card_le_card_of_injOn _
              (fun v hv => (Finset.mem_filter.1 hv).2) hinj.injOn
        _ ≤ A.card := Finset.card_image_le
    rw [hcard]
    push_cast
    exact ENNReal.div_le_div_right (by exact_mod_cast hle) _
  have := prEvent_le_prEvent_add_ofReal_discreteTVDist
    (do let rng ← seed; pure (f rng)) (simulateQ unifImpl (readAll buf)) (· ∈ S)
  rw [hreal] at this
  exact this.trans (add_le_add hideal (ENNReal.ofReal_le_ofReal (h (readAll buf) hb)))

/-! ## Computational premise -/

/-- A class of distinguishers against the generator: a predicate on an oracle program and a test
of its result. Lean has no notion of an efficient computation, so the class is given by hand, for
example the distinguishers that a bridge needs. -/
abbrev DistClass : Type 1 :=
  ∀ {α : Type}, OracleComp FillSpec (Result α) → (Result α → ProbComp Bool) → Prop

/-- Let:
* `fill` be a generator method with state type `R`, and `seed` a distribution on `R`;
* `n` be a byte budget, `C` a class of distinguishers and `ε` a bound.

`CompRng fill seed n C ε`: every distinguisher `(p, T)` in the class `C` with `ByteBound p n` has
`rngAdvantage fill seed p T ≤ ε`. -/
def CompRng {R : Type} (fill : Fill R) (seed : ProbComp R) (n : ℕ) (C : DistClass)
    (ε : ℝ≥0∞) : Prop :=
  ∀ {α : Type} (p : OracleComp FillSpec (Result α)) (T : Result α → ProbComp Bool),
    ByteBound p n → C p T → rngAdvantage fill seed p T ≤ ε

/-- `IdealRng` gives `CompRng` with `ε = 0` for every class. -/
theorem compRng_of_idealRng {R : Type} {fill : Fill R} {seed : ProbComp R} {n : ℕ}
    (h : IdealRng fill seed n) (C : DistClass) : CompRng fill seed n C 0 :=
  fun p T hp _ => (rngAdvantage_eq_zero_of_idealRng h p hp T).le

/-- `StatRng` with `ε` gives `CompRng` with `ε` for every class. -/
theorem compRng_of_statRng {R : Type} {fill : Fill R} {seed : ProbComp R} {n : ℕ} {ε : ℝ}
    (h : StatRng fill seed n ε) (C : DistClass) : CompRng fill seed n C (ENNReal.ofReal ε) :=
  fun p T hp _ => rngAdvantage_le_of_statRng h p hp T

/-! ## Generators that read a tape -/

/-- Let:
* `fill` be a generator method with state type `R`;
* `rel` be a relation between states and tapes;
* `skip k` be the number of tape bytes that a query of `k` bytes consumes.

`SkipTapeSim fill rel skip`: for every state `rng`, tape `tape` and query `s`, if `rel rng tape`
and `skip s.length ≤ tape.length`, then `fill rng s` succeeds, answers with the first `s.length`
bytes of `tape`, and returns a state `rng'` with `rel rng' (tape.drop (skip s.length))`.

`skipTapeFill skip` satisfies it with `rel` the equality (`skipTapeSim_skipTapeFill`). -/
def SkipTapeSim {R : Type} (fill : Fill R) (rel : R → List U8 → Prop) (skip : ℕ → ℕ) : Prop :=
  ∀ (rng : R) (tape : List U8) (s : Slice U8), rel rng tape → skip s.length ≤ tape.length →
    ∃ rng', fill rng s = Result.ok (rng', tapePrefix s tape) ∧
      rel rng' (tape.drop (skip s.length))

/-- `TapeSim fill rel`: `fill` reads a tape without skipping bytes. This is
`SkipTapeSim fill rel id`. -/
abbrev TapeSim {R : Type} (fill : Fill R) (rel : R → List U8 → Prop) : Prop :=
  SkipTapeSim fill rel id

theorem skipTapeSim_skipTapeFill (skip : ℕ → ℕ) : SkipTapeSim (skipTapeFill skip) Eq skip := by
  rintro rng tape s rfl h
  exact ⟨_, by simp [skipTapeFill, h], rfl⟩

theorem tapeSim_tapeFill : TapeSim tapeFill Eq := skipTapeSim_skipTapeFill id

/-- Under `SkipTapeSim fill rel skip`, a program within the budget `n`, run with `fill` from a
state related to a tape of at least `n` bytes, has the result of the same program run with
`skipTapeFill skip` on that tape. The final states are related by `rel`. -/
theorem run_of_skipTapeSim {R β : Type} {fill : Fill R} {rel : R → List U8 → Prop}
    {skip : ℕ → ℕ} (h : SkipTapeSim fill rel skip) (p : OracleComp FillSpec β) :
    ∀ (n : ℕ) (tape : List U8) (rng : R), SkipByteBound skip p n → n ≤ tape.length →
      rel rng tape →
      ∃ (b : β) (rng' : R) (tape' : List U8),
        (simulateQ (fillImpl (skipTapeFill skip)) p).run tape = Result.ok (b, tape') ∧
        (simulateQ (fillImpl fill) p).run rng = Result.ok (b, rng') ∧ rel rng' tape' := by
  induction p using OracleComp.inductionOn with
  | pure x =>
    intro n tape rng _ _ hr
    exact ⟨x, rng, tape, rfl, rfl, hr⟩
  | query_bind s k ih =>
    intro n tape rng hb hn hr
    rw [SkipByteBound, isQueryBound_query_bind_iff] at hb
    obtain ⟨hs, hk⟩ := hb
    obtain ⟨rng1, hfill, hr1⟩ := h rng tape s hr (le_trans hs hn)
    obtain ⟨b, rng', tape', ht, hf, hr'⟩ :=
      ih (tapePrefix s tape) (n - skip s.length) (tape.drop (skip s.length)) rng1 (hk _)
        (by rw [List.length_drop]; omega) hr1
    refine ⟨b, rng', tape', ?_, ?_, hr'⟩
    · rw [run_skipTapeFill_query_bind skip s k tape (le_trans hs hn)]
      exact ht
    · have hq : (fillImpl fill s).run rng = Result.ok (tapePrefix s tape, rng1) := by
        simp only [fillImpl, StateT.run, hfill]
        exact Aeneas.Std.bind_ok _ _
      simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, hq]
      exact (Aeneas.Std.bind_ok _ _).trans hf

/-- `run_of_skipTapeSim` for a generator that does not skip bytes. -/
theorem run_of_tapeSim {R β : Type} {fill : Fill R} {rel : R → List U8 → Prop}
    (h : TapeSim fill rel) (p : OracleComp FillSpec β) (n : ℕ) (tape : List U8) (rng : R)
    (hp : ByteBound p n) (hn : n ≤ tape.length) (hr : rel rng tape) :
    ∃ (b : β) (rng' : R) (tape' : List U8),
      (simulateQ (fillImpl tapeFill) p).run tape = Result.ok (b, tape') ∧
      (simulateQ (fillImpl fill) p).run rng = Result.ok (b, rng') ∧ rel rng' tape' :=
  run_of_skipTapeSim h p n tape rng hp hn hr

/-- `runProg` with the final state dropped, as a function of the run of the simulation. -/
theorem fst_runProg_eq {R α : Type} (fill : Fill R) (p : OracleComp FillSpec (Result α)) (rng : R)
    (b : Result α) (rng' : R) (hrun : (simulateQ (fillImpl fill) p).run rng = Result.ok (b, rng')) :
    Prod.fst <$> runProg fill p rng = b := by
  rw [fst_runProg_eq_bind, hrun]
  show Prod.fst <$> (pure (b, rng') : Result (Result α × R)) >>= id = b
  rw [map_pure, pure_bind, id]

/-- Let:
* `fill` be a generator method with `SkipTapeSim fill rel skip`, where `k ≤ skip k` for all `k`;
* `G : S → List.Vector U8 n` be a seed expansion and `init : S → R` an initial state, with
  `rel (init s) (G s).val` for every seed `s`;
* `(p, T)` be a distinguisher with `SkipByteBound skip p n`.

Theorem: the advantage of `(p, T)` against `fill` from `init s`, for a uniform seed `s`, is
`prgAdvantage ⟨G⟩ B`, where the adversary `B` runs `p` with `skipTapeFill skip` on the `n` bytes
it receives and gives the result to `T`. -/
theorem rngAdvantage_eq_prgAdvantage_skip {R S α : Type} [SampleableType S] {fill : Fill R}
    {rel : R → List U8 → Prop} {skip : ℕ → ℕ} (hskip : ∀ k, k ≤ skip k)
    (h : SkipTapeSim fill rel skip) {n : ℕ} (init : S → R)
    (G : S → List.Vector U8 n) (hinit : ∀ s, rel (init s) (G s).val)
    (p : OracleComp FillSpec (Result α)) (hp : SkipByteBound skip p n)
    (T : Result α → ProbComp Bool) :
    rngAdvantage fill (init <$> ($ᵗ S)) p T =
      PRGScheme.prgAdvantage ⟨G⟩
        (fun v => T (Prod.fst <$> runProg (skipTapeFill skip) p v.val)) := by
  have hreal : rngReal fill (init <$> ($ᵗ S)) p T =
      PRGScheme.prgRealExperiment ⟨G⟩
        (fun v => T (Prod.fst <$> runProg (skipTapeFill skip) p v.val)) := by
    simp only [rngReal, PRGScheme.prgRealExperiment, bind_map_left]
    congr 1
    funext s
    obtain ⟨b, rng', tape', ht, hf, -⟩ := run_of_skipTapeSim h p n (G s).val (init s) hp
      (by rw [(G s).property]) (hinit s)
    rw [fst_runProg_eq _ _ _ _ _ hf, fst_runProg_eq _ _ _ _ _ ht]
  have hideal : rngIdeal p T =ᵈ
      PRGScheme.prgIdealExperiment (fun v : List.Vector U8 n =>
        T (Prod.fst <$> runProg (skipTapeFill skip) p v.val)) := by
    have := ((skipTape_ideal skip hskip n p hp).bind_left T).symm
    simpa [rngIdeal, PRGScheme.prgIdealExperiment, tapeSeed, bind_assoc] using this
  rw [rngAdvantage, PRGScheme.prgAdvantage, hreal, hideal.evalDist_eq]

/-- `rngAdvantage_eq_prgAdvantage_skip` for a generator that does not skip bytes. The adversary
runs `p` with `tapeFill`. -/
theorem rngAdvantage_eq_prgAdvantage {R S α : Type} [SampleableType S] {fill : Fill R}
    {rel : R → List U8 → Prop} (h : TapeSim fill rel) {n : ℕ} (init : S → R)
    (G : S → List.Vector U8 n) (hinit : ∀ s, rel (init s) (G s).val)
    (p : OracleComp FillSpec (Result α)) (hp : ByteBound p n) (T : Result α → ProbComp Bool) :
    rngAdvantage fill (init <$> ($ᵗ S)) p T =
      PRGScheme.prgAdvantage ⟨G⟩ (fun v => T (Prod.fst <$> runProg tapeFill p v.val)) :=
  rngAdvantage_eq_prgAdvantage_skip (fun _ => le_rfl) h init G hinit p hp T

end BridgingExamples.Oracle

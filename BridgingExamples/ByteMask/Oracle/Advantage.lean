import BridgingExamples.ByteMask.Oracle.Bridge
import Common.Oracle.Advantage

/-!
# Bridge for `mask` with an advantage bound

`mask_bridge` in `Bridge.lean` needs `IdealRng` with the budget 1. This file states the bridge
without a premise on the generator: for every test `T`, the advantage of `T` in telling the
extracted `mask` from `Crypto.mask` is the advantage of the distinguisher `(maskProg v, T)`
against the generator (`mask_advantage`). If the generator satisfies `TapeSim` from the output of
a seed expansion `G` of `n ≥ 1` bytes, or `SkipTapeSim` with `roundUp4` and `n ≥ 4`, then this is
the PRG advantage of an explicit adversary against `G` (`mask_advantage_prg`,
`mask_advantage_prg_roundUp4`).
-/

namespace byte_mask.Oracle.Bridge

open Aeneas Aeneas.Std BridgingExamples BridgingExamples.Oracle byte_mask.Oracle.Spec OracleSpec
  OracleComp

/-- `maskProg v` asks for at most `n` bytes if `1 ≤ n`. -/
theorem maskProg_byteBound_of_le (v : U8) {n : ℕ} (hn : 1 ≤ n) : ByteBound (maskProg v) n := by
  simpa [ByteBound, maskProg, padBuf_length] using hn

/-- Let:
* `inst` be an implementation of `rand_core.RngCore` with state type `R`, and `seed` a
  distribution on `R`;
* `T` be a test on the result of `mask`.

Bridge theorem: the advantage of `T` in telling `mask inst rng v`, with `rng` drawn from `seed`
and the final state dropped, from `Result.ok <$> Crypto.mask v` is
`rngAdvantage inst.fill_bytes seed (maskProg v) T`. -/
theorem mask_advantage {R : Type} (inst : rand_core.RngCore R) (seed : ProbComp R) (v : U8)
    (T : Result (U8 × U8) → ProbComp Bool) :
    𝒟[do let rng ← seed
         T (Prod.fst <$> mask inst rng v)].boolDist
      𝒟[do let y ← Crypto.mask v
           T (Result.ok y)] =
    rngAdvantage inst.fill_bytes seed (maskProg v) T := by
  have hideal : rngIdeal (maskProg v) T =ᵈ
      (do let y ← Crypto.mask v
          T (Result.ok y)) := by
    simpa [rngIdeal, bind_assoc] using (maskProg_bridge v).bind_left T
  simp only [mask_eq_prog]
  rw [rngAdvantage, ← hideal.evalDist_eq]
  rfl

/-- Let:
* `inst` be an implementation of `rand_core.RngCore` with state type `R`, and `seed` a
  distribution on `R`;
* `T` be a test on the result of `mask`, with `(maskProg v, T)` in the class `C`.

Bridge theorem: under `CompRng inst.fill_bytes seed 1 C ε`, the advantage of `T` in telling
`mask inst rng v`, with `rng` drawn from `seed` and the final state dropped, from
`Result.ok <$> Crypto.mask v` is at most `ε`. -/
theorem mask_advantage_le {R : Type} (inst : rand_core.RngCore R) (seed : ProbComp R)
    {C : DistClass} {ε : ENNReal} (h : CompRng inst.fill_bytes seed 1 C ε) (v : U8)
    (T : Result (U8 × U8) → ProbComp Bool) (hT : C (maskProg v) T) :
    𝒟[do let rng ← seed
         T (Prod.fst <$> mask inst rng v)].boolDist
      𝒟[do let y ← Crypto.mask v
           T (Result.ok y)] ≤ ε := by
  rw [mask_advantage]
  exact h (maskProg v) T (maskProg_byteBound v) hT

/-- Let:
* `inst` be an implementation of `rand_core.RngCore` with `TapeSim inst.fill_bytes rel`;
* `G : S → List.Vector U8 n` be a seed expansion with `1 ≤ n`, and `init : S → R` an initial
  state with `rel (init s) (G s).val` for every seed `s`;
* `T` be a test on the result of `mask`.

Bridge theorem: the advantage of `T` in telling `mask inst rng v`, with `rng = init s` for a
uniform seed `s` and the final state dropped, from `Result.ok <$> Crypto.mask v` is
`prgAdvantage ⟨G⟩ B`, where the adversary `B` runs `maskProg v` with `tapeFill` on the `n` bytes
it receives and gives the result to `T`. -/
theorem mask_advantage_prg {R S : Type} [SampleableType S] (inst : rand_core.RngCore R)
    {rel : R → List U8 → Prop} (h : TapeSim inst.fill_bytes rel) {n : ℕ} (hn : 1 ≤ n)
    (init : S → R) (G : S → List.Vector U8 n) (hinit : ∀ s, rel (init s) (G s).val) (v : U8)
    (T : Result (U8 × U8) → ProbComp Bool) :
    𝒟[do let rng ← init <$> ($ᵗ S)
         T (Prod.fst <$> mask inst rng v)].boolDist
      𝒟[do let y ← Crypto.mask v
           T (Result.ok y)] =
    PRGScheme.prgAdvantage ⟨G⟩
      (fun w => T (Prod.fst <$> runProg tapeFill (maskProg v) w.val)) := by
  rw [mask_advantage]
  exact rngAdvantage_eq_prgAdvantage h init G hinit (maskProg v)
    (maskProg_byteBound_of_le v hn) T

/-- `maskProg v` costs at most `n` bytes if `4 ≤ n` and each query costs its length rounded up
to a multiple of 4. -/
theorem maskProg_skipByteBound_roundUp4 (v : U8) {n : ℕ} (hn : 4 ≤ n) :
    SkipByteBound roundUp4 (maskProg v) n := by
  simpa [SkipByteBound, maskProg, padBuf_length, roundUp4] using hn

/-- Let:
* `inst` be an implementation of `rand_core.RngCore` with
  `SkipTapeSim inst.fill_bytes rel roundUp4`;
* `G : S → List.Vector U8 n` be a seed expansion with `4 ≤ n`, and `init : S → R` an initial
  state with `rel (init s) (G s).val` for every seed `s`;
* `T` be a test on the result of `mask`.

Bridge theorem: the advantage of `T` in telling `mask inst rng v`, with `rng = init s` for a
uniform seed `s` and the final state dropped, from `Result.ok <$> Crypto.mask v` is
`prgAdvantage ⟨G⟩ B`, where the adversary `B` runs `maskProg v` with `skipTapeFill roundUp4` on
the `n` bytes it receives and gives the result to `T`. -/
theorem mask_advantage_prg_roundUp4 {R S : Type} [SampleableType S] (inst : rand_core.RngCore R)
    {rel : R → List U8 → Prop} (h : SkipTapeSim inst.fill_bytes rel roundUp4) {n : ℕ}
    (hn : 4 ≤ n) (init : S → R) (G : S → List.Vector U8 n) (hinit : ∀ s, rel (init s) (G s).val)
    (v : U8) (T : Result (U8 × U8) → ProbComp Bool) :
    𝒟[do let rng ← init <$> ($ᵗ S)
         T (Prod.fst <$> mask inst rng v)].boolDist
      𝒟[do let y ← Crypto.mask v
           T (Result.ok y)] =
    PRGScheme.prgAdvantage ⟨G⟩
      (fun w => T (Prod.fst <$> runProg (skipTapeFill roundUp4) (maskProg v) w.val)) := by
  rw [mask_advantage]
  exact rngAdvantage_eq_prgAdvantage_skip le_roundUp4 h init G hinit (maskProg v)
    (maskProg_skipByteBound_roundUp4 v hn) T

end byte_mask.Oracle.Bridge

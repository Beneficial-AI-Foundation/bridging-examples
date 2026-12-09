import BridgingExamples.ByteMask.Oracle.Bridge
import Common.Oracle.Advantage

/-!
# Bridge for `mask` with an advantage bound

`mask_bridge` in `Bridge.lean` needs `IdealRng` with the budget 1, an exact premise. This file
states the bridge without a premise on the generator. For every test `T`, the advantage of `T`
in telling the extracted `mask` from `Crypto.mask` is the advantage of the distinguisher
`(maskProg v, T)` against the generator (`mask_advantage`). If the generator reads the output of
a seed expansion `G`, this is the advantage of an explicit adversary against `G` as a PRG
(`mask_advantage_prg`).
-/

namespace byte_mask.Oracle.Bridge

open Aeneas Aeneas.Std BridgingExamples BridgingExamples.Oracle byte_mask.Oracle.Spec OracleSpec
  OracleComp

/-- `maskProg v` asks for at most `n` bytes if `1 ≤ n`. -/
theorem maskProg_byteBound_of_le (v : U8) {n : ℕ} (hn : 1 ≤ n) : ByteBound (maskProg v) n := by
  simpa [ByteBound, maskProg, padBuf_length] using hn

/-- For every test `T`, the advantage of `T` in telling `mask inst rng v`, with `rng` sampled by
`seed` and the final state dropped, from `Result.ok <$> Crypto.mask v` is
`rngAdvantage inst.fill_bytes seed (maskProg v) T`. The theorem has no premise on the
generator. -/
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

/-- Under the computational premise `CompRng inst.fill_bytes seed 1 C ε`, every test `T` such that
the distinguisher `(maskProg v, T)` is in the class `C` tells the extracted `mask` from
`Crypto.mask` with advantage at most `ε`. -/
theorem mask_advantage_le {R : Type} (inst : rand_core.RngCore R) (seed : ProbComp R)
    {C : DistClass} {ε : ENNReal} (h : CompRng inst.fill_bytes seed 1 C ε) (v : U8)
    (T : Result (U8 × U8) → ProbComp Bool) (hT : C (maskProg v) T) :
    𝒟[do let rng ← seed
         T (Prod.fst <$> mask inst rng v)].boolDist
      𝒟[do let y ← Crypto.mask v
           T (Result.ok y)] ≤ ε := by
  rw [mask_advantage]
  exact h (maskProg v) T (maskProg_byteBound v) hT

/-- Let `inst.fill_bytes` read a tape (`TapeSim inst.fill_bytes rel`), and let the generator start
from `init s` for a uniform seed `s`, related to the output `G s` of a seed expansion of `n ≥ 1`
bytes. Then the advantage of every test `T` in telling the extracted `mask` from `Crypto.mask` is
the PRG advantage against `G` of the adversary that runs `maskProg v` with `tapeFill` on the bytes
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

/-- `mask_advantage_prg` for a generator that consumes whole 32-bit words, as ChaCha20Rng does.
The one-byte query of `mask` consumes 4 bytes of the key stream, so the expansion `G` has
`n ≥ 4` bytes, and the adversary runs `maskProg v` with `skipTapeFill roundUp4`. -/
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

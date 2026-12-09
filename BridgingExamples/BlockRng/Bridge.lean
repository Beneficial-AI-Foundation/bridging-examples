import BridgingExamples.BlockRng.Spec
import Common.Oracle.Advantage

/-!
# `BlockRng` reads its key stream as a tape

`rand_core`'s `BlockRng`, and so ChaCha20Rng, answers `fill_bytes` with the next bytes of its key
stream, and consumes whole 32-bit words. So it satisfies `SkipTapeSim` with `skip = roundUp4` and
the relation `KeyStreamRel` (`skipTapeSim_blockRng`). The only premise on the block function is
that `generate` succeeds and its result does not depend on the old buffer.

Then a generator that starts with an empty buffer and a core from a uniform seed has the
advantage of a PRG adversary against the first `n` bytes of the block stream
(`blockRng_rngAdvantage_eq_prgAdvantage`). For ChaCha20, `g` is the ChaCha20 block function with
its counter, so the PRG is the ChaCha20 key stream.
-/

namespace block_rng.Bridge

open Aeneas Aeneas.Std BridgingExamples BridgingExamples.Oracle block_rng.Spec OracleSpec
  OracleComp

variable {R : Type}

/-- `fill_bytes` of `BlockRng` as a generator method. -/
def blockFill (inst : BlockRngCore R) : Fill (BlockRng R) := fun self dest =>
  BlockRng.fill_bytes inst self dest

/-- `BlockRng` reads its key stream and consumes whole words. -/
theorem skipTapeSim_blockRng (inst : BlockRngCore R) (g : R → R × Std.Array U32 64#usize)
    (hgen : ∀ c res, inst.generate c res = Result.ok (g c)) :
    SkipTapeSim (blockFill inst) (KeyStreamRel g) roundUp4 := by
  intro self tape s hrel hlen
  obtain ⟨⟨self', d'⟩, hrun, hd, hrel'⟩ := returns (fill_bytes_spec inst g hgen self tape hrel s hlen)
  refine ⟨self', ?_, hrel'⟩
  rw [blockFill, hrun]
  congr 2
  exact (Slice.eq_iff _ _).mpr (by rw [hd, tapePrefix, Slice.from_val])

/-- The bytes of the next `m` blocks number `256 * m`. -/
theorem coreBytes_length (g : R → R × Std.Array U32 64#usize) (c : R) (m : ℕ) :
    (coreBytes g c m).length = 256 * m := by
  induction m generalizing c with
  | zero => rfl
  | succ m ih => simp [coreBytes, ih]; ring

/-- The first `n` bytes of the block stream from the core state `c`. -/
def streamPrefix (g : R → R × Std.Array U32 64#usize) (n : ℕ) (c : R) : List.Vector U8 n :=
  ⟨(coreBytes g c n).take n, by simp [coreBytes_length]; omega⟩

/-- The state that `BlockRng::new` makes from a core: an empty buffer (`index = 64`). -/
def fresh (c : R) : BlockRng R :=
  { results := Std.Array.repeat 64#usize 0#u32, index := 64#usize, core := c }

theorem keyStreamRel_fresh (g : R → R × Std.Array U32 64#usize) (n : ℕ) (c : R) :
    KeyStreamRel g (fresh c) (streamPrefix g n c).val := by
  refine ⟨by simp [fresh], n, ?_⟩
  simp only [unread, fresh, streamPrefix]
  simpa using List.take_prefix n (coreBytes g c n)

/-- The reduction for `BlockRng`. Let `generate` compute `g` and let the generator start fresh
from the core `core0 s` of a uniform seed `s`. Then the advantage of a distinguisher `(p, T)`
whose queries cost at most `n` bytes, with the cost `roundUp4` of each query, is the PRG
advantage against the first `n` bytes of the block stream, of the adversary that runs `p` with
`skipTapeFill roundUp4`. -/
theorem blockRng_rngAdvantage_eq_prgAdvantage {S α : Type} [SampleableType S]
    (inst : BlockRngCore R) (g : R → R × Std.Array U32 64#usize)
    (hgen : ∀ c res, inst.generate c res = Result.ok (g c)) (core0 : S → R) {n : ℕ}
    (p : OracleComp FillSpec (Result α)) (hp : SkipByteBound roundUp4 p n)
    (T : Result α → ProbComp Bool) :
    rngAdvantage (blockFill inst) ((fun s => fresh (core0 s)) <$> ($ᵗ S)) p T =
      PRGScheme.prgAdvantage ⟨fun s => streamPrefix g n (core0 s)⟩
        (fun v => T (Prod.fst <$> runProg (skipTapeFill roundUp4) p v.val)) :=
  rngAdvantage_eq_prgAdvantage_skip le_roundUp4 (skipTapeSim_blockRng inst g hgen) _ _
    (fun s => keyStreamRel_fresh g n (core0 s)) p hp T

end block_rng.Bridge

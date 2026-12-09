import BridgingExamples.BlockRng.Spec
import Common.Oracle.Advantage

/-!
# `BlockRng` reads its key stream as a tape

The extracted copy of `rand_core`'s `BlockRng::fill_bytes` answers each request with the next
bytes of its key stream and consumes whole 32-bit words. So it satisfies `SkipTapeSim` with
`skip = roundUp4` and the relation `KeyStreamRel g` (`skipTapeSim_blockRng`). The premise on the
block function is `generate c res = ok (g c)` for every core state `c` and buffer `res`.

For a `BlockRng` with an empty buffer and a core from a uniform seed, every distinguisher
`(p, T)` with `SkipByteBound roundUp4 p n` then has the advantage of a PRG adversary against the
first `n` bytes of the block stream (`blockRng_rngAdvantage_eq_prgAdvantage`). In `rand_chacha` 0.9, one call of `generate` writes
64 words, four ChaCha20 blocks.
-/

namespace block_rng.Bridge

open Aeneas Aeneas.Std BridgingExamples BridgingExamples.Oracle block_rng.Spec OracleSpec
  OracleComp

variable {R : Type}

/-- `fill_bytes` of `BlockRng` as a generator method. -/
def blockFill (inst : BlockRngCore R) : Fill (BlockRng R) := fun self dest =>
  BlockRng.fill_bytes inst self dest

/-- Let:
* `inst` be a block function with core state type `R`;
* `g : R → R × Array U32 64` with `inst.generate c res = ok (g c)` for every `c` and `res`.

Theorem: `SkipTapeSim (blockFill inst) (KeyStreamRel g) roundUp4`. -/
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

/-- The state with the core `c`, a buffer of 64 zero words and the index 64 (an empty buffer).
If the buffer type is `[u32; 64]`, whose default is 64 zero words, then `rand_core`'s
`BlockRng::new` makes this state. -/
def fresh (c : R) : BlockRng R :=
  { results := Std.Array.repeat 64#usize 0#u32, index := 64#usize, core := c }

theorem keyStreamRel_fresh (g : R → R × Std.Array U32 64#usize) (n : ℕ) (c : R) :
    KeyStreamRel g (fresh c) (streamPrefix g n c).val := by
  refine ⟨by simp [fresh], n, ?_⟩
  simp only [unread, fresh, streamPrefix]
  simpa using List.take_prefix n (coreBytes g c n)

/-- Let:
* `inst` be a block function with core state type `R`;
* `g : R → R × Array U32 64` with `inst.generate c res = ok (g c)` for every `c` and `res`;
* `core0 : S → R` give the core state of a seed;
* `(p, T)` be a distinguisher with `SkipByteBound roundUp4 p n`.

Theorem: the advantage of `(p, T)` against `blockFill inst` from `fresh (core0 s)`, for a uniform
seed `s`, is `prgAdvantage ⟨fun s => streamPrefix g n (core0 s)⟩ B`, where the adversary `B`
runs `p` with `skipTapeFill roundUp4` on the `n` bytes it receives and gives the result to `T`. -/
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

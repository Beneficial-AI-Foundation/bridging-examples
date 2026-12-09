# Weaker premises on the generator

The two bridge approaches assume that the generator is exactly uniform: `IdealRng` in
`Common/Oracle/Rng.lean` (Oracle approach) and `fill_bytes_assumption` in
`BridgingExamples/ByteMask/Entropy/Bridge.lean` (Entropy approach). If the initial state is the
image of a uniform seed of `k` bytes, then neither premise holds for a budget above `k` bytes,
by a counting argument as in `statRng_lower_bound`. MlKemGenerate draws 64 bytes, and
ChaCha20Rng has a 32-byte seed. So for ChaCha20Rng both premises are false, and a bridge under
them says nothing about it.

This note compares four weaker premises and recommends options B and C. Each premise has a definition, a
bridge for ByteMask `mask`, and a result on which generators satisfy it. All the Lean files build
without `sorry`.

| File | Content |
|---|---|
| `Common/Oracle/SkipTape.lean` | `skipTapeFill`, a tape reader that skips bytes, and its ideal distribution (`skipTape_ideal`). |
| `Common/Oracle/Advantage.lean` | Options A, B and C: `StatRng`, `rngAdvantage`, `CompRng`, `SkipTapeSim`, and the reduction to PRG security. |
| `BridgingExamples/ByteMask/Oracle/Advantage.lean` | The ByteMask bridges for options A, B and C. |
| `BridgingExamples/ByteMask/Entropy/Advantage.lean` | Option D, the computational Entropy premise, its bridge and its limit. |
| `BridgingExamples/BlockRng/` | A copy of `rand_core`'s `BlockRng::fill_bytes`, extracted with Aeneas, and the proof that it satisfies the premise of option C. |

## What VCVio offers

VCVio is pinned at `8781bec` in `lakefile.toml`. These are the closest definitions.

| Definition | File | Use here |
|---|---|---|
| `discreteTVDist mx my : ℝ` | `VCVio/EvalDist/DiscreteTVDist.lean` | Statistical distance. It has `triangle`, `bind_le`, `map_le` and `prEvent_le_prEvent_add_ofReal_discreteTVDist`. |
| `measureETVDist`, `measure_absDiff_apply_le_measureETVDist` | `VCVio/EvalDist/MeasureTVDist/` | The extended distance. An event changes its probability by at most this distance. |
| `Measure.boolDist μ ν : ℝ≥0∞` | `ToMathlib/MeasureTheory/Measure/Bool.lean` | The advantage of a Boolean test: the distance between the two probabilities of `true`. |
| `PRGScheme S R`, `prgAdvantage` | `VCVio/CryptoFoundations/PRG.lean` | A PRG `gen : S → R` and the advantage of an adversary `R → ProbComp Bool`. |
| `BoundedAdversary` | `VCVio/CryptoFoundations/SecExp.lean` | An adversary with a bound on the number of queries. |

VCVio defines asymptotic efficiency (`IsPPTBy` and `EfficientFor` in
`VCVio/CryptoFoundations/Asymptotics/`). The bridges here are for one fixed byte budget, so the
options below use the concrete form: the advantage of an adversary against a scheme is at most,
or equal to, the advantage of an explicit reduction against an assumption.

## Option A: statistical distance

`StatRng fill seed n ε` says that for every oracle program `p` within the byte budget `n`, the
run of `p` with the generator is at `discreteTVDist` at most `ε` from the run of `p` with
`unifImpl`. `IdealRng` is the case `ε = 0`.

- Bridge. Every test has advantage at most `ε` (`rngAdvantage_le_of_statRng`). For ByteMask, this
  follows from `mask_advantage_le` with `compRng_of_statRng`.
- Composition. The same as `IdealRng`: several calls form one program with the sum of their
  budgets. The final generator state is dropped.
- Limit (`statRng_lower_bound`). If the support of `seed` is in a finite set `A` of states, then
  `1 ≤ A.card / 256 ^ n + ε` for every `n ≤ Usize.max`. The witness asks for `n` bytes and
  returns them. If the initial state is the image of a uniform 32-byte seed, as for
  ChaCha20Rng's `from_seed`, then take `A` to be that image. Then `A.card ≤ 256 ^ 32`, and for `n = 64` the theorem gives
  `ε ≥ 1 - 2 ^ -256`.

Option A does not solve the problem of MlKemGenerate. It fits a generator whose state
distribution has enough entropy for the budget and whose output is close to uniform. It does
not describe OsRng in this model. The state of OsRng is zero-sized, so a Lean `fill` for it with
that state type is a function of one state, and `statRng_lower_bound` with `A.card = 1` gives
`ε ≥ 1 - 1 / 256 ^ n`. The real OsRng reads fresh bytes from the operating system on each call,
which a `Fill` cannot express.

## Option B: advantage of an explicit distinguisher

`rngAdvantage fill seed p T` is the advantage of a distinguisher against the generator. The
distinguisher is an oracle program `p` and a probabilistic test `T` of its result. The real
experiment (`rngReal`) samples a state from `seed`, runs `p` with `fill`, drops the final state
and runs `T`. The ideal experiment (`rngIdeal`) runs `p` with `unifImpl` and runs `T`. The
advantage is the `boolDist` of the two experiments, in the form of VCVio's `prgAdvantage`.

- Bridge without a premise. For every test `T`, the advantage of `T` in telling the Rust function
  from the Crypto model is equal to `rngAdvantage fill seed p T`, where `p` is the oracle program
  of the Rust function. For ByteMask this is `mask_advantage`:

  ```lean
  𝒟[do let rng ← seed; T (Prod.fst <$> mask inst rng v)].boolDist
    𝒟[do let y ← Crypto.mask v; T (Result.ok y)] =
  rngAdvantage inst.fill_bytes seed (maskProg v) T
  ```

  A security proof about the Crypto model then transfers to the Rust code with one more term:
  the advantage of the reduction `(maskProg v, T)` against the generator. `boolDist_triangle`
  adds the two terms.
- Premise form. `CompRng fill seed n C ε` says that every distinguisher in the class `C` within
  the budget `n` has advantage at most `ε`. `C` is a parameter. The bridge
  under it is `mask_advantage_le`. `IdealRng` gives `CompRng` with `ε = 0`
  (`compRng_of_idealRng`), and `StatRng` gives it with the same `ε` (`compRng_of_statRng`).
- Composition. Several calls on one generator form one program with the sum of their budgets,
  as in the Oracle approach. In spqr's protocol code, `generate` and `encaps1` are called in
  different send steps, and each step takes a generator from its caller. Some of spqr's tests
  pass one generator to both, for example the round-trip test in `src/incremental_mlkem768.rs`
  and `balanced_healing` in `src/v1.rs`. A bridge for both calls has one program with a budget
  of 64 + 32 bytes. The final state is dropped.
- Generators that satisfy a bound. For a uniform tape within its length, the advantage is zero.
  For ChaCha20Rng, a bound is a cryptographic assumption. Option C equates the advantage of each
  distinguisher within the budget with a PRG advantage.

## Option C: a tape reader on a PRG

Option C splits the generator into a deterministic part and a cryptographic part.

1. `SkipTapeSim fill rel skip` is deterministic. If `rel rng tape` holds and the query `s` costs
   at most `tape.length` bytes, that is `skip s.length ≤ tape.length`, then `fill rng s`
   succeeds, answers with `tapePrefix s tape`, and returns a state that `rel`
   relates to `tape` without its first `skip s.length` bytes. A generator that does not skip
   bytes has `skip = id` (`TapeSim`). `skipTapeFill skip` satisfies the condition with `rel` the
   equality.
2. The initial state is `init s` for a uniform seed `s`, and `rel (init s) (G s)` holds, where
   `G s` is the first `n` bytes of the key stream. `G` is a VCVio `PRGScheme`.

- Bridge. `rngAdvantage_eq_prgAdvantage_skip`: if `k ≤ skip k` for all `k`, then for every
  distinguisher `(p, T)` whose queries cost at most `n` bytes in total
  (`SkipByteBound skip p n`), `rngAdvantage` is equal to
  `prgAdvantage ⟨G⟩ B`. The adversary `B` runs `p` with `skipTapeFill skip` on the `n` bytes it
  receives and gives the result to `T`. The ideal side uses `skipTape_ideal`: bytes that the
  reader skips are uniform and unused, so a uniform tape read with skips gives uniform answers.
  For ByteMask, `mask_advantage_prg` (no skips) and `mask_advantage_prg_roundUp4` (whole words)
  apply this.
- Composition and state. `run_of_skipTapeSim` relates the final state of the real run to the
  unread tape. So the state is kept for functional reasoning, and a later call continues on the
  rest of the tape. The distinguisher still does not see the state.

### The `BlockRng` copy satisfies the premise

`rand_chacha` 0.9 implements `fill_bytes` with `rand_core::block::BlockRng`. Its
`fill_via_chunks` (`rand_core` 0.9.5, `src/impls.rs`) consumes a whole 4-byte word when a request
ends in the middle of a word. So the right `skip` is `roundUp4`, the rounding up to a multiple
of 4. The 1-byte request of ByteMask consumes 4 bytes. The 64-byte request of MlKemGenerate
consumes 64 bytes.

The example `BridgingExamples/BlockRng/` proves this for the code. `rust/src/lib.rs` copies
`BlockRng::fill_bytes` and `generate_and_set` from `rand_core` 0.9.5, with the block function
`BlockRngCore::generate` as a trait method. Aeneas extracts it without axioms. Then:

- `fill_via_chunks_spec`: `fill_via_chunks` fills the first `min dest.length (4 * src.length)`
  bytes with the words of `src` and consumes `min ((dest.length + 3) / 4) src.length` words.
- `fill_bytes_spec`: let `generate c res = ok (g c)` for all `c` and `res`. If
  `KeyStreamRel g self T` holds (the buffer index is at most 64 and `T` is a prefix of the
  unread key stream of `self`) and `roundUp4 L ≤ T.length`, then `fill_bytes` fills a buffer of
  `L` bytes with the first `L` bytes of `T`, and the final state is related to `T` without its
  first `roundUp4 L` bytes.
- `skipTapeSim_blockRng`: `BlockRng` satisfies `SkipTapeSim` with `skip = roundUp4` and the
  relation `KeyStreamRel`.
- `blockRng_rngAdvantage_eq_prgAdvantage`: for a fresh `BlockRng` (empty buffer, as
  `BlockRng::new` makes it) on a core from a uniform seed, every distinguisher `(p, T)` with
  `SkipByteBound roundUp4 p n` has the advantage of a PRG adversary against the first `n` bytes
  of the block stream.

The one premise on the block function is that `generate` succeeds and its result does not
depend on the old buffer: `generate c res = ok (g c)`. In `rand_chacha` 0.9, `generate` calls
`refill4`, which writes four ChaCha20 blocks, 64 words, into the buffer. This is not proved here,
because the block function is not extracted.

The copy differs from `rand_core` in three ways. The pinned Aeneas has no model of the iterator
methods `chunks_exact_mut`, `by_ref` and `for_each`, so `fill_via_chunks` uses an index loop with
the same result. The buffer is `[u32; 64]`, not an associated type. `fill_via_chunks` is not
generic over the word type. The comments in `lib.rs` state these differences.

## Option D: a computational Entropy premise

`CompEntropy rngCore statesRng C ε` replaces the exact Entropy premise with an
advantage bound. The test sees the result of one call of `fill_bytes`, final state included, and
the ideal side is uniform bytes with a fresh state from `statesRng n'`.

- Bridge. `mask_comp_bridge`: for `n ≥ 1`, every test whose composition with the rest of
  `mask` is in `C` has advantage at most `ε`. The exact premise gives `ε = 0` (`compEntropy_of_exact`).
- Composition. The premise gives a real state to the next call. A bridge for several calls is
  not proved here. It needs `C` to contain the tests of each hybrid step.
- Limit (`compEntropy_lower_bound`). Let the state after a call determine the bytes of the
  call, and let `fill_bytes` succeed on a buffer of `k` bytes from every state of
  `statesRng n`. Then `recoverTest`, the test that recomputes the bytes, has advantage at least
  `1 - 1 / 256 ^ k`. So if `k ≤ n` and `C` contains `recoverTest`, then option D holds only
  with `ε ≥ 1 - 1 / 256 ^ k`.
- ChaCha20Rng. Its state holds the key, the block counter, the stream identifier, the current
  buffer of 64 words and the index into the buffer. From these and the length of the last request, the bytes of the
  last call can be recomputed. So we expect option D to hold for
  ChaCha20Rng only with `ε` close to 1. This is not proved in Lean, because the block function
  and the ChaCha20Rng state are not extracted.

## Recommendation

Use option B for the bridges, and option C to connect them to a standard assumption.

- The bridge theorem for each example is an advantage equality in the form of `mask_advantage`.
  It has no generator premise, so it is never vacuous. Its proof reuses the distribution bridge
  (`maskProg_bridge`) and the program equality (`mask_eq_prog`).
- For the extracted `BlockRng` copy with a block function `g`,
  `blockRng_rngAdvantage_eq_prgAdvantage` turns the generator term into the PRG advantage of an
  explicit adversary against the first `n` bytes of the block stream of `g`. For ChaCha20Rng,
  `g` is the refill of four ChaCha20 blocks. The block function and the ChaCha20Rng wrapper are
  not extracted.
- Option A stays for generators that are close to uniform. Option D is not used for ChaCha20Rng,
  for the reason in its ChaCha20Rng point.

For MlKemGenerate the bridge has this shape: for every test `T`, the advantage of `T` in telling
`generate`, run from a sampled state, from the Crypto model is `rngAdvantage fill seed
(generateProg) T`, where `generateProg` asks for 64 bytes and applies `derive`. It still needs
the Spec (the byte equalities) and the premise on `derive`. These are not written.

## Open points

- The ChaCha20 block function is not extracted. `BlockRng` takes it as `g`, and the PRG security
  of its key stream is the cryptographic assumption. The reduction from the PRF security of the
  block function to the PRG security of the stream is standard, but it is not in Lean.
- ChaCha20Rng wraps `BlockRng` in its own `RngCore` instance, whose `fill_bytes` calls
  `self.rng.fill_bytes`. This wrapper is not extracted.
- `CompRng` takes the class of distinguishers as a parameter. A class defined by VCVio's
  asymptotic efficiency notions needs a security parameter, which the examples do not have.
- `statRng_lower_bound` needs `n ≤ Usize.max`, because the witness asks for all `n` bytes in one
  query.

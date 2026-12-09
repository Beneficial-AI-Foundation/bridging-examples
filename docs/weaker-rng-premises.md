# Weaker premises on the generator

The two bridge approaches assume that the generator is exactly uniform: `IdealRng` in
`Common/Oracle/Rng.lean` (Oracle approach) and `fill_bytes_assumption` in
`BridgingExamples/ByteMask/Entropy/Bridge.lean` (Entropy approach). A generator that expands a
seed of `k` bytes satisfies neither premise for a budget above `k` bytes. MlKemGenerate draws 64
bytes. For ChaCha20Rng, which has a 32-byte seed, both premises are false, and a bridge under
them says nothing.

This note compares three weaker premises and recommends one. The Lean prototype is in
`Common/Oracle/Advantage.lean` and `BridgingExamples/ByteMask/Oracle/Advantage.lean`. Both files
build without `sorry`.

## What VCVio offers

VCVio is pinned at `8781bec` in `lakefile.toml`. These are the closest definitions.

| Definition | File | Use here |
|---|---|---|
| `discreteTVDist mx my : ℝ` | `VCVio/EvalDist/DiscreteTVDist.lean` | Statistical distance. It has `triangle`, `bind_le`, `map_le` and `eq_zero_of_evalDistEq`. |
| `measureETVDist`, `measure_absDiff_apply_le_measureETVDist` | `VCVio/EvalDist/MeasureTVDist/` | The extended distance. An event changes its probability by at most this distance. |
| `Measure.boolDist μ ν : ℝ≥0∞` | `ToMathlib/MeasureTheory/Measure/Bool.lean` | The advantage of a Boolean test: the distance between the two probabilities of `true`. It has `boolDist_triangle`. |
| `PRGScheme S R`, `prgAdvantage` | `VCVio/CryptoFoundations/PRG.lean` | A PRG `gen : S → R` and the advantage of an adversary `R → ProbComp Bool`. |
| `BoundedAdversary` | `VCVio/CryptoFoundations/SecExp.lean` | An adversary with a bound on the number of queries. |

VCVio has no notion of running time or of an efficient adversary. Its security statements are in
concrete form: the advantage of an adversary against a scheme is at most, or equal to, the
advantage of an explicit reduction against an assumption. The candidates below follow this form.

## Candidate A: statistical distance

`StatRng fill seed n ε` says that for every oracle program `p` within the byte budget `n`, the
run of `p` with the generator is at `discreteTVDist` at most `ε` from the run of `p` with
`unifImpl`. `IdealRng` is the case `ε = 0`.

- Bridge conclusion. The equality of distributions becomes a distance bound. Every test has
  advantage at most `ε` (`rngAdvantage_le_of_statRng`, proved).
- Composition. The same as `IdealRng`: several calls form one program with the sum of their
  budgets. The final generator state is dropped.
- Generators that satisfy it. A tape of bytes that are close to uniform, for example an OS
  generator with a small bias. Seed expansion does not satisfy it. If the seed has `N` states,
  then the program that returns all `n` bytes is at distance at least `1 - N / 256 ^ n`. For
  ChaCha20Rng and 64 bytes, `ε ≥ 1 - 2 ^ -256`. This bound is not proved in Lean.

Candidate A does not solve the problem of MlKemGenerate. It is useful only to model a generator
that is close to uniform but not exactly uniform.

## Candidate B: advantage of an explicit distinguisher

`rngAdvantage fill seed p T` is the advantage of a distinguisher against the generator. The
distinguisher is an oracle program `p` and a probabilistic test `T` of its result. The real
experiment (`rngReal`) samples a state from `seed`, runs `p` with `fill`, drops the final state
and runs `T`. The ideal experiment (`rngIdeal`) runs `p` with `unifImpl` and runs `T`. The
advantage is the `boolDist` of the two experiments, in the form of VCVio's `prgAdvantage`.

- Bridge conclusion. The bridge has no premise on the generator. For every test `T`, the
  advantage of `T` in telling the Rust function from the Crypto model is equal to
  `rngAdvantage fill seed p T`, where `p` is the oracle program of the Rust function. For
  ByteMask this is `mask_advantage` (proved):

  ```lean
  𝒟[do let rng ← seed; T (Prod.fst <$> mask inst rng v)].boolDist
    𝒟[do let y ← Crypto.mask v; T (Result.ok y)] =
  rngAdvantage inst.fill_bytes seed (maskProg v) T
  ```

  A security proof about the Crypto model then transfers to the Rust code with one more term:
  the advantage of the reduction `(maskProg v, T)` against the generator. `boolDist_triangle`
  adds the two terms.
- Premise form. If a premise is wanted, it is
  `∀ p T, ByteBound p n → (p, T) ∈ C → rngAdvantage fill seed p T ≤ ε` for a class `C` of
  distinguishers. Lean cannot define "efficient", so `C` must be given by hand. If `C` contains
  all distinguishers, then the premise is candidate A again. The reduction form avoids `C`.
- Relation to the other premises. `IdealRng` gives advantage zero
  (`rngAdvantage_eq_zero_of_idealRng`, proved). `StatRng` gives advantage at most `ε`.
- Composition. Several calls form one program with the sum of their budgets, as in the Oracle
  approach. spqr calls `generate` and then `encaps1` on one generator, so a bridge for both
  calls has one program with a budget of 64 + 32 bytes. The final state is dropped.
- Why the final state stays hidden. A computational version of the Entropy premise would say
  that the output and the next state together are indistinguishable from uniform bytes and a
  fresh state. A generator satisfies this only if it is forward secure. ChaCha20Rng is not: its
  state contains the key, and the key determines the earlier output. So the distinguisher must
  not see the state.
- Generators that satisfy a bound. Advantage is not a premise that one proves for a concrete
  generator. For the tape it is zero. For ChaCha20Rng a bound is a cryptographic assumption.
  Candidate C reduces it to a standard assumption.

## Candidate C: a tape reader on a PRG

Candidate C splits the generator into two parts.

1. `TapeSim fill rel` is a deterministic condition. If `rel rng tape` holds and the query `s`
   asks for at most `tape.length` bytes, then `fill rng s` succeeds, answers with the first
   `s.length` bytes of `tape`, and returns a state that `rel` relates to the rest of the tape.
   `tapeFill` satisfies it with `rel` the equality (`tapeSim_tapeFill`, proved).
2. The initial state is `init s` for a uniform seed `s`, and `rel (init s) (G s)` holds, where
   `G s` is the first `n` bytes of the key stream. `G` is a VCVio `PRGScheme`.

- Bridge conclusion. `rngAdvantage_eq_prgAdvantage` (proved): for every distinguisher `(p, T)`
  within the budget `n`, `rngAdvantage` is equal to `prgAdvantage ⟨G⟩ B`. The adversary `B`
  runs `p` with `tapeFill` on the `n` bytes it receives and gives the result to `T`. For
  ByteMask this is `mask_advantage_prg` (proved). The PRG security of `G` is the only
  cryptographic assumption, in VCVio's own definition.
- Composition and state. `run_of_tapeSim` (proved) relates the final state of the real run to
  the unread tape. So the state is kept for functional reasoning: a later call continues on the
  rest of the tape. The distinguisher still does not see the state.
- Generators that satisfy it. `TapeSim` is a functional property of the Rust code, so a proof
  for a concrete generator is possible in Lean in principle. For ChaCha20Rng, `rel rng tape`
  says that `tape` is the unread part of the key stream of `rng`. The PRG assumption on the
  ChaCha20 key stream follows from the usual PRF assumption on the ChaCha20 block function. That
  reduction is standard, but it is not in Lean.

### Limit: ChaCha20Rng skips bytes

`rand_chacha` 0.9 implements `fill_bytes` with `rand_core::block::BlockRng`. Its
`fill_via_chunks` (`rand_core` 0.9.5, `src/impls.rs`) consumes a whole 4-byte word when a request
ends in the middle of a word. The rest of the word is skipped. So ChaCha20Rng satisfies
`TapeSim` only for requests whose lengths are multiples of 4. The 64-byte request of
MlKemGenerate qualifies. The 1-byte request of ByteMask does not: it consumes 4 bytes.

The fix is a generalization of `tapeFill` that drops `roundUp4 s.length` bytes after each
answer, together with a byte budget that counts the rounded lengths. Skipped uniform bytes do
not change the distribution, so the proof of `tape_sim` carries over. This is not done.

## Recommendation

Use candidate B for the bridges, and candidate C to connect them to a standard assumption.

- The bridge theorem for each example is an advantage equality in the form of `mask_advantage`.
  It has no generator premise, so it is never vacuous, and its proof reuses the existing
  distribution bridge (`maskProg_bridge`) and the program equality (`mask_eq_prog`).
- For a seeded generator, `rngAdvantage_eq_prgAdvantage` turns the generator term into the PRG
  advantage of an explicit adversary. The functional condition `TapeSim` is a separate
  obligation on the generator code.
- Candidate A is not needed for MlKemGenerate. It stays as a corollary for generators that are
  close to uniform.

For MlKemGenerate the bridge has this shape: for every test `T`, the advantage of `T` in telling
`generate`, run from a sampled state, from the Crypto model is `rngAdvantage fill seed
(generateProg) T`, where `generateProg` asks for 64 bytes and applies `derive`. It still needs
the Spec (the byte equalities) and the premise on `derive`. With ChaCha20Rng and candidate C, the
generator term becomes `prgAdvantage` of the 64-byte ChaCha20 key stream.

## Open points

- `rngAdvantage` uses the Oracle approach: the generator is a `Fill R`, and the program sees only
  the answers. The Entropy approach has no computational version that keeps the state visible,
  for the reason in candidate B.
- The skipping tape reader for ChaCha20Rng, described above.
- A proof of `TapeSim` for an extracted ChaCha20Rng. This needs an extraction of `rand_chacha`
  and `rand_core::block`.
- Candidate B bounds one distinguisher at a time. A statement over a class of efficient
  distinguishers needs a cost model, which VCVio does not have.

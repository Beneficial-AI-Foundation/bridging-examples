# Two calls of `mask`: Oracle and Entropy bridges

This note compares two bridges for the same composite: two calls of the extracted `mask` on one
generator. The second call starts from the state that the first call returns. Its input can
depend on the output of the first call.

The Lean is in these files:

- `BridgingExamples/ByteMask/Entropy/Bridge.lean`: the Entropy `mask_twice_bridge` and
  `crypto_mask_count`.
- `Common/Correspondence.lean`: `bind_call_states`, the chaining lemma for Entropy bridges.
- `BridgingExamples/ByteMask/Oracle/Bridge.lean`: `maskTwiceProg`, its lemmas and the Oracle
  `mask_twice_bridge`.
- `BridgingExamples/ByteMask/Strength.lean`: the Entropy assumption implies the Oracle assumption,
  and the stuck generator, a counterexample.

## The two theorems

The Entropy bridge assumes `fill_bytes_assumption rngCore statesRng`. The start state comes from
`statesRng n`, with `n ≥ 2`. The Crypto side is `Crypto.mask n value` followed by
`Crypto.mask m (value' masked)`, where `m` is the count that the first call returns. The
conclusion includes the final state: it comes from `statesRng m'`, where `m'` is the count that
the second call returns, independently of the two outputs. So a third call can start from it.

The Oracle bridge assumes `fill_bytes_assumption inst seed 2`, that is `IdealRng` with a budget of
two bytes. The start state comes from `seed`. The Crypto side is `Crypto.mask v` followed by
`Crypto.mask (v' y)`. The conclusion drops the final state.

## Proof size

The counts are lines of proof, without statements and docstrings.

| Part | Entropy | Oracle |
| --- | --- | --- |
| New definitions | none | `maskTwiceRest` (5 lines), `maskTwiceProg` (3 lines) |
| Reduction to a program | none | `mask_twice_eq_prog`: 24 lines |
| Side condition | `crypto_mask_count`: 5 lines | `maskTwiceProg_byteBound`: 5 lines |
| Distribution | none | `maskTwiceProg_bridge`: 7 lines |
| Bridge | 3 lines, one term | 2 lines |
| Total for the example | 8 lines | 38 lines and 8 lines of definitions |

The Entropy proof also uses `bind_call_states` (9 lines). It is in `Common/` and does not depend
on the example, so each example writes it zero times.

For comparison, the one-call bridges cost 22 lines (Entropy `mask_bridge`) and 25 lines plus a
3-line definition (Oracle `mask_eq_prog`, `maskProg_byteBound`, `maskProg_bridge`, `mask_bridge`).
The Oracle count leaves out the helper lemmas `maskRest_of_val` and `head_bijective`.

## What is reused and what is proved again

The Entropy proof applies `bind_call_states` to the one-call `mask_bridge` twice. The one-call
bridge needs `1 ≤ n`, so the second call needs the count after the first call to be at least 1.
`crypto_mask_count` gives this count: `Crypto.mask n` returns `n - 1`. A composite of `k` calls
needs `k - 1` applications of `bind_call_states` and one count fact for each call.

The Oracle proof reuses `maskProg`, `mask_eq_prog` and `maskProg_bridge`. It does not reuse the
one-call `mask_bridge`, because that theorem drops the final state and holds only at the budget 1.
Each new composite needs four new parts:

1. A program for the composite. `Result` is not an inductive type in Aeneas, so the program
   splits on the first result through `Result.match`.
2. A reduction lemma, which is an unconditional equality. Most of its 24 lines go to case splits
   on `Result` with `resultCases`, in the generator run and in the first result.
3. A byte bound for the program.
4. The distribution of the program under `unifImpl`. This part composes `maskProg_bridge` twice
   and is short.

Generic lemmas in `Common/Oracle/Rng.lean` could shorten parts 1 to 3: a `runProg` lemma for a
program followed by a continuation on its result, and a lemma that adds byte bounds. These lemmas
do not exist yet. Even with them, the Oracle bridge needs the assumption at a new budget for each
composite.

## Strength of the assumptions

All results in this section are in `BridgingExamples/ByteMask/Strength.lean`.

The Entropy assumption is stronger. If `rngCore` satisfies it with the family `statesRng`, then
`rngCore` satisfies the Oracle assumption with the seed `statesRng n` and the budget `n`, for
every `n` (`oracle_of_entropy`, 36 lines with `entropy_sim` and `fst_runProg`).

The converse is false. The stuck generator `stuckRng` shows this. Its state is one byte `x`. Its
`fill_bytes` fills the buffer with copies of `x` and keeps `x`. With a uniform `x`:

- It satisfies the Oracle assumption at the budget 1 (`oracle_stuckRng`).
- It satisfies the Entropy assumption for no `statesRng` (`not_entropy_stuckRng`). After a call
  for one byte, the state is the returned byte, but the Entropy assumption makes them
  independent.

The stuck generator also shows that the Oracle budget matters:

- Two calls of `mask` use the same pad `x` twice (`mask_twice_stuckRng`). So the two calls do not
  have the distribution of two independent `Crypto.mask` calls (`not_mask_twice_stuckRng`).
- So it does not satisfy the Oracle assumption at the budget 2 (`not_oracle_stuckRng_two`).

## Summary

The Entropy bridge for two calls costs 8 lines in the example, plus a 9-line generic lemma that
all examples share. The bridges chain because each one describes the final state. The Oracle
bridge costs 46 lines. It needs a new program, a new reduction, a new byte bound and a new
probability proof for the composite, and the assumption at the larger budget. In return, the
Oracle assumption is strictly weaker. For example, it accepts the stuck generator at the budget 1.

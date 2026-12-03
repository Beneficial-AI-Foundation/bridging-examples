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
- `BridgingExamples/ByteMask/rust/src/lib.rs`: the Rust `mask_pair`. Its extraction is in
  `BridgingExamples/ByteMask/Aeneas.lean`, and its bridges are `mask_pair_bridge` in both
  `Bridge.lean` files.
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
| New definitions | none | `maskTwiceProg` (5 lines) |
| Reduction to a program | none | `mask_twice_eq_prog`: 3 lines |
| Side condition | `crypto_mask_count`: 5 lines | `maskTwiceProg_byteBound`: 1 line |
| Distribution | none | `maskTwiceProg_bridge`: 2 lines |
| Bridge | 3 lines, one term | 3 lines |
| Total for the example | 8 lines | 9 lines and 5 lines of definitions |

These counts are after the rewrite with `mask_eq_map` (see `docs/demonic-specs-for-bridges.md`).
Before it, the Oracle column was 38 lines and 8 lines of definitions, and the reduction alone was
24 lines.

The Entropy proof also uses `bind_call_states` (9 lines). It is in `Common/` and does not depend
on the example, so each example writes it zero times.

For comparison, the one-call bridges cost 9 lines (Entropy `mask_bridge`) and 21 lines plus a
2-line definition (Oracle `mask_eq_run`, `mask_eq_prog`, `maskProg_byteBound`, `maskProg_bridge`,
`mask_bridge`). Both use the 4-line `mask_eq_map` of their `Spec.lean`. The Oracle count leaves
out the helper lemma `head_bijective`.

## What is reused and what is proved again

The Entropy proof applies `bind_call_states` to the one-call `mask_bridge` twice. The one-call
bridge needs `1 ≤ n`, so the second call needs the count after the first call to be at least 1.
`crypto_mask_count` gives this count: `Crypto.mask n` returns `n - 1`. A composite of `k` calls
needs `k - 1` applications of `bind_call_states` and one count fact for each call.

The Oracle proof reuses `maskProg`, `mask_eq_prog` and `maskProg_bridge`. It does not reuse the
one-call `mask_bridge`, because that theorem drops the final state and holds only at the budget 1.
Each new composite needs four new parts:

1. A program for the composite. `maskProg` has no `Result` inside, because `mask` does not fail
   after `fill_bytes` returns (`mask_eq_map`). So the composite is a plain `do` block.
2. A reduction lemma, which is an unconditional equality. It is `simp` with `mask_eq_run` and the
   generic `runProg_ok_map`, with no case split on `Result`.
3. A byte bound for the program.
4. The distribution of the program under `unifImpl`. This part composes `maskProg_bridge` twice.

Even with these lemmas, the Oracle bridge needs the assumption at a new budget for each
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

## The extracted `mask_pair`

The sections above bridge a composite that is written in Lean. This section bridges a Rust
function with two calls, which Aeneas extracts. In `BridgingExamples/ByteMask/rust/src/lib.rs`,
`mask_pair(rng, v1, v2)` calls `mask(rng, v1)`, then `mask(rng, v2 ^ c1)`, where `c1` is the first
masked byte. So the second input depends on the first output. It returns the two pairs.

Aeneas extracts `mask_pair` as a `do` block: a call of `mask`, the XOR in `lift`, a second call of
`mask` on the state that the first call returns, and `ok`. The lemma `mask_pair_eq` states that
this is the composite of the sections above, with `v' := fun y => v2 ^^^ y.2`. The proof is
`simp only [mask_pair, lift, bind_ok]` and `rfl`. It does not depend on the bridge style. Each
style has its own `Spec.lean`, so the lemma is in both, as `mask_eq_map` is.

Each `mask_pair_bridge` rewrites with `mask_pair_eq` and applies the `mask_twice_bridge` of its
style. The statements are the statements of `mask_twice_bridge` with `mask_pair` on the left and
`v2 ^^^ masked.2` as the second input.

| Part | Entropy | Oracle |
| --- | --- | --- |
| `mask_pair_eq` | 2 lines | 2 lines |
| `mask_pair_bridge` | 2 lines | 2 lines |
| Total for `mask_pair` | 4 lines | 4 lines |
| Reused | `mask_twice_bridge` | `mask_twice_bridge` |
| Total from the one-call bridge | 12 lines | 18 lines and 5 lines of definitions |

So on the extracted function, the two styles cost the same 4 lines. The difference is in the step
before: the bridge for two calls costs 8 lines in the Entropy style and 14 lines in the Oracle
style. The Entropy style gets it from the one-call `mask_bridge`. The Oracle style proves it again
from the program `maskProg`.

The two bridges for `mask_pair` also differ in what a caller can reuse. The Entropy
`mask_pair_bridge` describes the final state, so a Rust function that calls `mask_pair` and then
`mask` chains it with `bind_call_states`. The Oracle `mask_pair_bridge` drops the final state and
holds at the budget 2. A caller that makes more calls needs a new program, a new reduction, a new
byte bound, a new distribution proof and the assumption at a larger budget.

## Summary

The Entropy bridge for two calls costs 8 lines in the example, plus a 9-line generic lemma that
all examples share. The bridges chain because each one describes the final state. The Oracle
bridge costs 14 lines. It needs a new program, a new reduction, a new byte bound and a new
probability proof for the composite, and the assumption at the larger budget. In return, the
Oracle assumption is strictly weaker. For example, it accepts the stuck generator at the budget 1.

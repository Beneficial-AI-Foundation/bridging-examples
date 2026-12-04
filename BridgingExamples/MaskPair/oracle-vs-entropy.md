# Mask Pair: Oracle and Entropy bridges for several generator calls

This example compares the Oracle and Entropy bridge styles on Rust code that calls the generator
more than once. The crate in `rust/src/lib.rs` has two functions:

- `mask(rng, v)` calls `fill_bytes` once on a one-byte buffer and returns `(pad, v ^ pad)`.
- `mask_pair(rng, v1, v2)` calls `mask(rng, v1)`, then `mask(rng, v2 ^ first.1)`. The second
  input depends on the first output. The function returns the two pairs.

Aeneas extracts both functions into `Aeneas.lean`. The example does not import other examples. It
adds `vectorHead_bijective` to `Common/Byte.lean` and `fst_runProg` to `Common/Oracle/Rng.lean`.

## Files

- `Lemmas.lean`: generic lemmas that do not mention the example. `bind_eq_map_of_spec` turns a
  spec of the rest of a function into an equation. `bind_call_states` chains two Entropy bridges.
  `runProg_ok_map` and `run_query_map` compute oracle programs.
- `Spec.lean`: `mask_eq_map` (`mask` is a map over its one `fill_bytes` call) and `mask_pair_eq`
  (`mask_pair` is two calls of `mask`). Both bridge styles use it.
- `Oracle/Crypto.lean`, `Entropy/Crypto.lean`: `Crypto.mask` and `Crypto.mask_pair`. The Entropy
  versions also take and return the number of bytes that can still be drawn.
- `Oracle/Bridge.lean`, `Entropy/Bridge.lean`: the bridges for `mask` and `mask_pair`.
- `Strength.lean`: the Entropy assumption implies the Oracle assumption, and a stuck generator
  shows that the converse is false.

## The two `mask_pair` theorems

The Entropy `mask_pair_bridge` assumes `fill_bytes_assumption rngCore statesRng`. The start state
comes from `statesRng n`, with `n ≥ 2`. The conclusion is that `mask_pair` returns `Result.ok` of
the outputs of `Crypto.mask_pair n v1 v2` and a final state. The final state comes from
`statesRng n'`, independently of the outputs, where `n'` is the count that `Crypto.mask_pair`
returns. So a later call can start from that state.

The Oracle `mask_pair_bridge` assumes `fill_bytes_assumption inst seed 2`, which is `IdealRng`
with a budget of two bytes. The start state comes from `seed`. The conclusion drops the final
state: the outputs of `mask_pair` have the distribution of `Result.ok <$> Crypto.mask_pair v1 v2`.

## What each style reuses from the `mask` bridges

The Entropy proof applies `bind_call_states` once, with the one-call `mask_bridge` for each of the
two calls. The theorem `mask_bridge` is used as it is. The second call needs at least one byte left
after the first call, so the proof also needs `crypto_mask_count`: `Crypto.mask n` returns `n - 1`.

The Oracle proof does not use the one-call `mask_bridge`. That theorem drops the final state, so
it says nothing about the state that the second call starts from. The proof reuses the parts
below it: the program `maskProg`, the reduction `mask_eq_run` and the distribution
`maskProg_bridge`. It adds four parts for `mask_pair`:

1. The program `maskPairProg`: `maskProg v1`, then `maskProg (v2 ^^^ y.2)`.
2. The reduction `mask_pair_eq_prog`: the extracted `mask_pair` is `maskPairProg` run with
   `fill_bytes`.
3. The byte bound `maskPairProg_byteBound`: the program asks for at most two bytes.
4. The distribution `maskPairProg_bridge`: under uniform bytes, the program has the distribution
   of `Crypto.mask_pair`. It composes `maskProg_bridge` twice.

The bridge then applies the assumption at the new budget 2.

## Line counts

A count is the number of lines in the body of a definition or proof, after its statement. Comment
lines, docstrings and the Crypto definitions are not counted.

| Part | Entropy | Oracle |
| --- | --- | --- |
| `mask_pair_eq` (Spec) | 2 | 2 |
| New program | none | `maskPairProg`: 3 |
| Reduction to a program | none | `mask_pair_eq_prog`: 3 |
| Side condition | `crypto_mask_count`: 4 | `maskPairProg_byteBound`: 1 |
| Distribution | none | `maskPairProg_bridge`: 2 |
| `mask_pair_bridge` | 4 | 3 |
| Total for `mask_pair` | 10 | 14 |

`mask_pair_eq` is one theorem in `Spec.lean`. It is in both columns because both bridges use it.

For comparison, the `mask` bridges cost 5 lines in the Entropy style (`mask_bridge`) and 16 lines
in the Oracle style (`maskProg`, `mask_eq_run`, `mask_eq_prog`, `maskProg_byteBound`,
`maskProg_bridge`, `mask_bridge`), plus `vectorHead_bijective` from `Common/Byte.lean`. Both
styles use the 4-line `mask_eq_map` of `Spec.lean`.

The generic lemmas in `Lemmas.lean` are not in the table. The Entropy proof uses
`bind_call_states` (9 lines). The Oracle proofs use `runProg_ok_map` and `run_query_map` (8 lines
together). `Spec.lean` uses `bind_eq_map_of_spec` (4 lines).

## More calls

This example has two calls. It does not prove a bridge for a longer chain, so the cost of more
calls is not measured. The two styles compose at different levels:

- The Entropy bridge theorems compose directly, because each one describes the final state. A
  third call would need one more `bind_call_states` and a proof that one byte is left after
  `Crypto.mask_pair`, for example from `crypto_mask_count` applied to each call.
- The Oracle bridge theorems do not compose, because they drop the final state.
  The Oracle style composes programs instead. A third call would need a new program, reduction,
  byte bound and distribution proof. Each one can come from the parts for the calls by general
  lemmas on binds: `simulateQ_bind` and `StateT.run_bind` for the reduction, `isQueryBound_bind`
  for the byte bound, and `EvalDistEq.bind_congr` for the distribution. For `mask_pair`, each of
  these parts is at most 3 lines. The bridge then applies the assumption once, at the budget 3.
  A generic lemma could also bundle the reduction, byte bound and distribution steps for a bind
  of two programs, as `bind_call_states` does for the Entropy bridges. This example does not
  have such a lemma for the Oracle style, so the Oracle column does not show that option.

## Strength of the two assumptions

All results in this section are in `Strength.lean`.

The Entropy assumption is the stronger one. If `rngCore` satisfies it with the family
`statesRng`, then `rngCore` satisfies the Oracle assumption with the seed `statesRng n` and the
budget `n`, for every `n` (`oracle_of_entropy`).

The converse is false. The stuck generator `stuckRng` has one byte `x` of state. Its
`fill_bytes` fills the buffer with copies of `x` and keeps `x`. With a uniform `x`:

- It satisfies the Oracle assumption at the budget 1 (`oracle_stuckRng`). So the Oracle
  `mask_bridge` applies to it.
- It satisfies the Entropy assumption for no `statesRng` (`not_entropy_stuckRng`). After a call
  for one byte, the state is the returned byte, but the Entropy assumption makes them
  independent.

The stuck generator also shows that the Oracle budget matters. On it, `mask_pair` uses the pad
`x` twice (`mask_pair_stuckRng`). With a uniform `x` and the inputs `v1 = v2 = 0`, `mask_pair`
with the final state dropped does not have the distribution of `Result.ok <$> Crypto.mask_pair 0 0`
(`not_mask_pair_stuckRng`). So the Oracle assumption at the budget 2 is false for it
(`not_oracle_stuckRng_two`). A generator that satisfies the Oracle assumption at one budget can
fail it at a larger budget. One Entropy assumption gives the Oracle assumption at every budget
(`oracle_of_entropy`).

## Summary

For `mask_pair`, the Entropy bridge costs 10 lines and reuses the theorem `mask_bridge` as it is.
The Oracle bridge costs 14 lines. It reuses the parts below `mask_bridge`, and it needs a new
program and the assumption at the budget 2. The Entropy bridges compose because each one describes
the final state. The Oracle assumption is strictly weaker, so the Oracle bridges hold for more
generators, for example `stuckRng` at the budget 1.

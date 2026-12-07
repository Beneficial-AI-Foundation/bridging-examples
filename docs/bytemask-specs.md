# A spec of `mask` for the ByteMask bridges

This note reports a change to the program side of the ByteMask Oracle and Entropy bridges. Both
bridges now use one spec of `mask`: an equality that gives the result of `mask` for every
generator and every result of its `fill_bytes` call. Its proof uses a Hoare triple for the code
after the call, for every answer of the call.

## What changed

The spec is `mask_spec`, in `ByteMask/Spec.lean`:

```lean
theorem mask_spec {R : Type} (inst : rand_core.RngCore R) (rng : R) (v : U8) :
    mask inst rng v = (fun (rng1, b) => (maskOut v b, rng1)) <$> inst.fill_bytes rng padBuf
```

For every generator, `mask` calls `fill_bytes` once on `padBuf`. For every answer `b` of that
call, it returns `maskOut v b` and the state that `fill_bytes` returned. `maskOut v b` is the pad
`padOf b` and `v ^^^ padOf b`. `padOf b` is the first byte of the one-byte zero array written back
from `b` by `Array.from_slice`, as in the extracted code. `padOf` copies no case of
`Array.from_slice` by hand. Because `from_slice` and the read of byte 0 always return, the code
after the call never fails or diverges.

The proof unfolds `mask` up to the `fill_bytes` call. Then it applies `bind_eq_map_of_spec` in
`Common/Result.lean`. The premise of that lemma is a Hoare triple for the code after the call, for
every answer of the call. `simp` proves it. The conclusion is an equality that holds for
every result of the call, so a failure or divergence of `fill_bytes` is the result of `mask`.
This proof depends on the shape of the extracted `mask`. On main, five proofs unfolded `mask`: the
two old `mask_spec` lemmas, the Oracle `mask_eq_prog` and `maskRest_of_val`, and the Entropy
`mask_bridge`. Now only the new `mask_spec` unfolds it.

`ByteMask/Spec.lean` replaces `Oracle/Spec.lean` and `Entropy/Spec.lean`. ProbSmoke has the same
layout: one `Spec.lean` beside `Aeneas.lean`, shared by its two bridges. The two old `mask_spec`
lemmas are gone: no proof used them, and each follows from the new `mask_spec` by `simp`. Each
stated only the case where `fill_bytes` returns one byte. The new `mask_spec` covers every
outcome, and its docstring states the one-byte case in words. The explorer finds it by its name.

In the Oracle bridge, `maskProg` now has the type `OracleComp FillSpec (U8 × U8)`, with no
`Result` inside. The definitions `constRng`, `maskRest` and `constFill` and the lemma
`maskRest_of_val` are gone. `maskProg` follows `Crypto.mask` line by line, with the query in place
of the uniform sample. The lemma `maskProg_eq_map` restates it as `maskOut v` mapped over the
query. `mask_eq_prog` is one rewrite with `mask_spec`, `maskProg_eq_map` and two generic
lemmas in `Common/Oracle/Rng.lean`: `run_query_map` (the simulation of one query followed by a
function) and `runProg_ok_map` (`runProg` on `Result.ok <$> p` is the simulation of `p`).
`maskProg_bridge` now states the distribution of `Crypto.mask v`, and `mask_bridge` adds
`Result.ok`.

In the Entropy bridge, `mask_bridge` rewrites with `mask_spec`. The inline `hmask` equation and
the bookkeeping for the buffer length are gone.

Part of the gain in `maskProg_bridge` and the Entropy `mask_bridge` does not come from the spec.
Neither proof now has a `match` on the list of a vector of length 1. `maskProg_bridge` splits the
uniform vector into its head and an empty tail with `evalDistEq_uniformSample_vector_succ` from
VCVio, so the lemma `head_bijective` is gone. In the Entropy proof `simp` closes the goal.
`maskProg_bridge` also uses `change` in place of a local equation.

The statements of the bridge theorems `mask_bridge` and `unmask_bridge` do not change.

## Line counts

The counts are lines of proof, without statements and docstrings. Definitions count all their
lines.

| Part | Before | After |
| --- | --- | --- |
| Spec of `mask` | 7 (two old `mask_spec`) | 5 (`mask_spec`, `padOf`, `maskOut`) |
| Oracle: definitions | 10 (`constRng`, `maskRest`, `maskProg`) | 4 (`maskProg`) |
| Oracle: `mask_eq_prog` with `maskRest_of_val` (before) or `maskProg_eq_map` (after) | 6 | 3 |
| Oracle: `maskProg_bridge` and `head_bijective` | 22 | 7 |
| Entropy: `mask_bridge` | 22 | 7 |
| Generic lemmas in `Common/` | 6 (`constFill`, `runProg_query`) | 9 (4 lemmas, `runProg_query` included) |

By file, the ByteMask Spec and Bridge files go from 287 to 227 lines: `Oracle/Bridge.lean` from 132
to 107, `Entropy/Bridge.lean` from 89 to 75, and the two Spec files (66 lines) become one of 45
lines. The other ByteMask Lean files do not change.

The generic lemmas pay off when calls are composed. In the closed PR #22, the Oracle reduction for
two calls of `mask` was a 24-line proof, mostly case splits on `Result`. The MaskPair example
(PR #28) reduces its two-call `mask_pair` in 3 lines with the same lemmas. MaskPair keeps its own
copies of them in `MaskPair/Lemmas.lean`.

## Finding

The gain comes from the shape of the spec, not from `step`: the proof of `mask_spec` uses
`bind_eq_map_of_spec` and `simp`, and no `step`. What helps is the statement: `mask` is a total
function of the answer of `fill_bytes`, mapped over that call. Then the oracle program has no
`Result` layer, and a composite needs no case split on `Result`.

A spec that holds for every generator does not give the distribution alone. A triple such as
"the result is `((pad, v ^^^ pad), rng1)` for some pad and state" also holds for a generator whose `fill_bytes`
always writes the same byte `c`. The pad of that generator is a point mass, and the pad of
`Crypto.mask` is uniform. `mask_spec` holds for every generator too. So the equality to a model
(`mask_eq_prog`), the assumption on the generator (`fill_bytes_assumption`) and the distribution of
the model (`maskProg_bridge`) stay.

## Limits

The gain applies only when the code after the call always returns a value: it neither fails nor
diverges. On main, `maskProg` returned a `Result` because `maskRest` inherited the type of the
extracted code, although that code always returns `ok`. `mask_spec` proves that it always returns
`ok`, so `maskProg` can apply the plain function `maskOut v`. If the code after a call can fail or
diverge, no such proof exists. The spec then maps the answer to a `Result`, and the oracle program
returns a `Result`, as `runProg_query` allows and as every program does on main. In a program with
several such calls, a later query runs only after an `ok`, so the program must match on the `Result`
of each call except the last.

`runProg` and `fill_bytes_assumption` take only programs that return a `Result`, as on main. Because
`maskProg` no longer returns a `Result`, `mask_eq_prog` is about `Result.ok <$> maskProg v`,
`maskProg_byteBound` bounds that program, and `mask_bridge` maps `maskProg_bridge` through
`Result.ok`. Plain programs in `runProg` and `fill_bytes_assumption` would remove this wrapper, but
would also change ProbSmoke and OneTimePad.

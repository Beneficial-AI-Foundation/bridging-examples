# Demonic specs for the ByteMask bridges

This note reports an experiment. The program side of the ByteMask Oracle and Entropy bridges was
rewritten with an Aeneas-style demonic spec, proved with the `step` tactic. A demonic spec
quantifies over every answer of a call that the code does not control. Here that call is
`fill_bytes`. The question was whether the bridges get shorter.

The short answer: the bridges get shorter, mostly the two-call Oracle reduction (24 lines to 3).
The gain comes from the shape of the spec, not from `step`. A demonic spec does not give the
distribution, so the equality to a model and the generator assumption stay.

## What changed

The spec of `mask` is `mask_eq_map`, in `Oracle/Spec.lean` and `Entropy/Spec.lean`:

```lean
theorem mask_eq_map {R : Type} (inst : rand_core.RngCore R) (rng : R) (v : U8) :
    mask inst rng v = (fun p => (maskOut v p.2, p.1)) <$> inst.fill_bytes rng padBuf
```

It says: for every generator, `mask` calls `fill_bytes` once, and for every answer `b` of that
call it returns `maskOut v b` and the state that `fill_bytes` returned. `maskOut v b` is the pad
read from `b` and `v ^^^ pad`. It is a total function: if `b` does not have one byte,
`Array.from_slice` keeps the zero buffer and the pad is `0`. So the rest of `mask` never fails.

The proof unfolds `mask` up to the `fill_bytes` call, then applies a generic lemma in
`Common/Result.lean`:

```lean
theorem bind_eq_map_of_spec (x : Result α) {k : α → Result β} {g : α → β}
    (h : ∀ a, spec (k a) (· = g a)) : bind x k = g <$> x
```

The premise is a demonic spec: a Hoare triple for the continuation, for every answer `a`. `step*`
proves it. The conclusion holds for every result of `x`, so failures and divergence of
`fill_bytes` pass through. A triple alone cannot say that, because a triple only describes
success.

Two generic lemmas in `Common/Oracle/Rng.lean` turn this shape into the Oracle reduction:

- `run_query_map`: the simulation of one query followed by `f` is `f <$> fill rng s`, with the
  state swapped into place.
- `runProg_ok_map`: a program with no `Result` inside, run as `Result.ok <$> p`, runs as its
  simulation.

Because the rest of `mask` never fails, the Oracle program is now
`maskProg v : OracleComp FillSpec (U8 × U8)`, with no `Result` inside. The old program
needed `constRng`, `maskRest` and a `Result` in each answer. The two-call program is a plain
`do` block, with no `Result.match`. The reduction `mask_twice_eq_prog` becomes `simp` with
`mask_eq_run`, then `rfl`.

The Entropy bridge uses `mask_eq_map` in place of its inline `hmask` equation and the slice
bookkeeping around it.

## Line counts

The counts are lines of proof, without statements and docstrings. Definitions count all their
lines.

| Part | Before | After |
| --- | --- | --- |
| Oracle, one call: definitions | 10 (`constRng`, `maskRest`, `maskProg`) | 5 (`maskProg`, `padOf`, `maskOut`) |
| Oracle, one call: proofs | 28 | 25, with `mask_eq_map` (4) |
| Oracle, two calls: definitions | 8 (`maskTwiceRest`, `maskTwiceProg`) | 5 (`maskTwiceProg`) |
| Oracle, two calls: reduction `mask_twice_eq_prog` | 24 | 3 |
| Oracle, two calls: byte bound | 5 | 1 |
| Oracle, two calls: distribution | 7 | 2 |
| Oracle, two calls: bridge | 2 | 3 |
| Entropy, one call: `mask_bridge` | 22 | 9, plus `mask_eq_map` (4) and `padOf` (2) |
| Entropy, two calls | 8 | 8 |
| New generic lemmas in `Common/` | none | 12 (`bind_eq_map_of_spec`, `run_query_map`, `runProg_ok_map`) |

The Oracle two-call bridge goes from 38 lines and 8 lines of definitions to 9 lines and 5 lines of
definitions. `Oracle/Bridge.lean` goes from 226 to 170 lines, and `Entropy/Bridge.lean` from 124 to
111 lines. With the new spec lemmas, docstrings and generic lemmas, the total line count of the
Lean files does not change much (113 lines added, 112 removed).

## What `step` did and did not do

`step*` proves the continuation spec in `mask_eq_map`: it steps through `index_usize` and the
`^^^`. The same equality also has a 3-line proof with `simp` alone and no spec:

```lean
  simp only [mask, lift, Array.to_slice_mut, Aeneas.Std.bind_ok, uncurry_eq]
  congr 1; funext p
  by_cases h : p.2.val.length = 1 <;> simp [padOf, Array.from_slice, Array.index_usize, h]
```

So for this one-line function `step` does not save lines. The savings come from the statement:
"`mask` is a total function of the answer of `fill_bytes`, mapped over that call". With it, the
oracle program has no `Result` layer, and the case splits on `Result` go away. For longer
functions, `step` would carry more of the proof, but this was not measured.

A triple that `step` can use in a caller was also tried:

```lean
theorem mask_spec' (inst : rand_core.RngCore R) (rng : R) (v : U8)
    (P : R × Slice U8 → Prop) (hfill : inst.fill_bytes rng padBuf ⦃ p => P p ⦄) :
    mask inst rng v ⦃ r => ∃ p, P p ∧ r = ((padOf p.2, v ^^^ padOf p.2), p.1) ⦄
```

`step with hfill` steps over the generator call, and the proof is 10 lines. It is not in the
branch, because the bridges need equalities that hold for every generator, also for generators
that fail. A triple says nothing about failure. No custom spec had to be registered with
`#register_spec_info`, as `Coin.lean` does: the standard `spec` is enough for the continuation,
because `fill_bytes` is outside it.

## Effect bridge

The Effect bridge is on the branch `probsmoke-bytemask-effect-bridge`, which builds against
the patched Aeneas. This branch does not have the patch. The following was checked with
`lake env lean` in that checkout, and is not in this branch:

```lean
theorem random_spec (n : Nat) : Result.random n ⦃ _ => True ⦄ :=
  (WP.spec_random n).mpr fun _ => trivial

theorem mask_spec_random {R : Type} (inst : rand_core.RngCore R)
    (h : rand_core.RngCore.fill_bytes_assumption inst) (rng : R) (v : U8) :
    mask inst rng v ⦃ r => ∃ pad, r = ((pad, v ^^^ pad), rng) ⦄ := by
  unfold mask
  step*
  rw [h rng s]
  step with random_spec as ⟨bytes⟩
  step*

def constPadRng (c : U8) : rand_core.RngCore Unit where
  next_u32 _ := Result.fail .panic
  next_u64 _ := Result.fail .panic
  fill_bytes rng _ := Result.ok (rng, (Array.repeat 1#usize c).to_slice)

theorem mask_spec_const (c : U8) (v : U8) :
    mask (constPadRng c) () v ⦃ r => ∃ pad, r = ((pad, v ^^^ pad), ()) ⦄ := by
  unfold mask constPadRng
  step*
```

`spec_random` is a `simp` lemma, not a `step` lemma, so the 2-line `random_spec` wraps it. The
Effect bridge needs `mask_eq`, an equality to `toResult` of the model `maskModel`. The triple
cannot give it: the triple forgets which bytes `random` returned and how often.

## A demonic spec does not give the distribution

The claim holds. `mask_spec_const` above proves the same triple as `mask_spec_random` for a
generator whose pad is always `c`. The pad of that generator is a point mass, and the pad of
`Crypto.mask` is uniform. So no theorem of the form "triple implies distribution" can exist.

The same holds for `mask_eq_map`. It is true for every generator, also for the constant one and
for `stuckRng` in `Strength.lean`. It fixes how `mask` uses the answer of `fill_bytes`, but not how
the answers are distributed.

So these parts stay:

- the equality of the code to a model: `mask_eq_prog` (Oracle), the `mask_eq_map` rewrite before
  `bind_call` (Entropy), `mask_eq` (Effect);
- the assumption on the generator: `fill_bytes_assumption` (Oracle and Entropy), or an
  interpreter of `Result.random` (Effect, not written yet);
- the distribution of the model: `maskProg_bridge` and `maskTwiceProg_bridge` (Oracle), the
  `Crypto.fill_bytes` step (Entropy), `maskModel_bridge` (Effect).

## Verdict

Keep the rewrite. The two-call Oracle reduction is now as short as the Entropy chaining, and the
three generic lemmas apply to any extracted function that calls `fill_bytes` once and does not
fail after it. Do not expect `step` to be the reason: the gain comes from stating the spec as
"total function of the answer, mapped over the call". For a function that calls `fill_bytes`
more than once, the spec needs one map or bind per call, and the generic lemmas would need a
version for several queries.

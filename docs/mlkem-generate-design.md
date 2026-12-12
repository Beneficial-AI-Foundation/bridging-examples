# MlKemGenerate: findings and design decisions

The MlKemGenerate example models `generate` from spqr's `src/incremental_mlkem768.rs`. The goal
is to stay as close to the real code as the extraction pipeline allows. This note records what
we found in spqr and libcrux, the options we considered, and what we decided. It also lists
the facts that the later Spec and Bridge must state.

## Sources

- spqr `src/incremental_mlkem768.rs`: `Keys` and `generate`. spqr pins `libcrux-ml-kem = 0.0.10`
  with `default-features = false` and the features `incremental` and `mlkem768`, and `rand 0.9`.
- libcrux-ml-kem 0.0.10 `src/mlkem.rs`, module `mlkem768::incremental`: `KeyPairCompressedBytes`,
  `from_seed`, `pk1`, `pk2` and `sk`. We read this code on docs.rs. The local libcrux checkout
  (0.0.7) has the same code for this struct.

spqr's code:

```rust
pub fn generate<R: Rng + CryptoRng>(rng: &mut R) -> Keys {
    let mut randomness = [0u8; libcrux_ml_kem::KEY_GENERATION_SEED_SIZE];
    rng.fill_bytes(&mut randomness);
    let k = incremental::KeyPairCompressedBytes::from_seed(randomness);
    Keys { hdr: k.pk1().to_vec(), ek: k.pk2().to_vec(), dk: k.sk().to_vec() }
}
```

## Finding: the public keys are parts of the private key

In libcrux, `KeyPairCompressedBytes` is one array of 2400 bytes. Its doc comment gives the
layout `dk | (t | ⍴) | H(ek) | z`. In this layout, `dk` is the serialized CPA private key, the
first 1152 bytes (libcrux `ind_cca/incremental/types.rs`, `to_bytes_compressed`). spqr uses the
name `dk` for the whole array. The accessors return parts of this one array:

| Accessor | Bytes of `value` | spqr field |
|---|---|---|
| `sk()` | 0 to 2399 (all) | `dk` |
| `pk2()` | 1152 to 2303 | `ek` |
| `pk1()` | 2304 to 2367 | `hdr` |

So spqr's `ek` and `hdr` are copies of parts of spqr's `dk`. The first version of the example had three
independent arrays and lost this fact.

## Decisions

### 1. The libcrux key derivation is a trait with a static method

The Rust code has a trait `FromSeed` with
`fn from_seed(randomness: [u8; 64]) -> [u8; 2400]`. The local `KeyPairCompressedBytes::from_seed`
calls `K::from_seed` and wraps the result. `generate` takes `K` as a type parameter and calls
`KeyPairCompressedBytes::from_seed::<K>(randomness)`.

Options we considered:

- A real dependency on `libcrux-ml-kem = "=0.0.10"`. This is the exact code. We tried it, and it
  did not work. See "The libcrux dependency trial" below.
- A trait method with a `&self` receiver and a `kem: &K` argument. This was the first version.
  The receiver allows hidden state, and spqr has no such argument.
- A static trait method that returns `Self`. Then the trait needs a second method, for example
  `into_bytes(self) -> [u8; 2400]`, to give `generate` the bytes.
- A local free function with the libcrux signature, marked opaque for Charon. Rust requires a
  body, and a dummy body is a Rust path that behaves differently from libcrux. This also needs
  extraction settings for one example.

The static method that returns the concrete buffer has the smallest difference from libcrux. The
additions are the trait, the type parameter `K` and the turbofish at the call.

### 2. The key pair is one buffer, with libcrux's accessors

`KeyPairCompressedBytes` has one private field `value: [u8; 2400]`. `pk1`, `pk2` and `sk` are
libcrux's code: the same offsets, the same `try_from(..).unwrap()`, and the same comments. The ML-KEM-768
sizes are literals, because libcrux computes them in constant expressions and `const fn`s that the example does not copy.

Options we considered:

- Three independent arrays (the first version). This is simple, but it loses the overlap.
- One buffer, copied with direct subslices in `generate`. The proofs are shorter, but
  `generate` no longer has spqr's shape.
- A trait with an associated key pair type and accessors. The overlap stays an assumption.

The extracted accessors are transparent. Aeneas models array range indexing,
`TryFrom<&[T]> for &[T; N]` and `Result::unwrap`, so `Aeneas.lean` has no axioms. The only
opaque operations that `generate` calls are two trait methods: `FromSeed::from_seed` and `RngCore::fill_bytes`.

### 3. The generator bound stays `Rng + CryptoRng`

This is spqr's bound. In Lean, `generate` gets two `RngCore` instances: one through `Rng`, one
through `CryptoRng`. `fill_bytes` uses the one through `Rng`
(`randrngRngInst.rand_coreRngCoreInst`). The `CryptoRng` instance is not used.

Options we considered:

- `CryptoRng` only, as in OneTimePad. This gives one instance. Behavior at run time is the same,
  but the signature differs from spqr.
- `RngCore` only, as in ByteMask and ProbSmoke. This drops the cryptographic marker.

The second instance costs nothing while no theorem uses it.

## The libcrux dependency trial

We ran three trials with the pinned Charon and Aeneas. The trial crate depends on
`libcrux-ml-kem = "=0.0.10"` with spqr's features. It contains spqr's `generate` without the
`hax_lib::ensures` clause.

1. The default extraction (`--preset aeneas`) succeeds and writes one Lean file. But
   `KeyPairCompressedBytes` is `axiom ... : Type`, and `from_seed`, `pk1`, `pk2` and `sk` are
   axioms. The Lean code cannot see the byte layout. If `generate` succeeds, the types of the
   accessors fix the lengths of `hdr`, `ek` and `dk`. No proof can show that `generate`
   succeeds, or that the bytes of `hdr` and `ek` are parts of `dk`.
2. With `--extract-opaque-bodies`, `--include` for the struct and its accessors, and `--opaque`
   for `from_seed`, Charon also translates library bodies (`to_vec`, array `clone`, iterator
   code). The pinned Aeneas then fails in `PrePasses.remove_useless_joins`.
3. With the same `--include` and `--opaque` options and without `--extract-opaque-bodies`, the
   extraction succeeds. `KeyPairCompressedBytes` becomes a structure with the field
   `value : Array U8 2400#usize`, but `from_seed`, `pk1`, `pk2` and `sk` are still axioms. So the
   offsets of `pk1` and `pk2` are still hidden.

Two more facts from the trial. libcrux 0.0.10 brings in a second rand (`rand 0.10` through
`libcrux-traits`), so the extracted names become `rand_1` and `rand_core_1`. spqr's lockfile
also has rand 0.9 and rand 0.10 (0.9.1 and 0.10.2; the trial resolves 0.9.2 and 0.10.4). The lockfile grows from 3 to 77 packages.

Result: we keep the copied libcrux code. If Aeneas can translate the accessors without the
library bodies, a real dependency is worth another try.

## Codex review

Codex reviewed the three choices and recommended the same decisions. Its points that we took:

- The Rust trait does not state what `from_seed` computes. In the extracted Lean,
  `from_seed` is a function of the seed, so a Rust implementation with hidden state is outside
  the model. The premise of item 3 adds that `from_seed` succeeds and agrees with `derive`.
- A spec that checks only lengths does not catch a copy of private bytes into `ek`. The spec
  must state the byte equalities.
- The extra output file was the wrong concern. The real gate was whether the accessors stay
  transparent.
- With `Rng + CryptoRng`, the RNG premise goes on the instance that `generate` calls.

## Obligations for the Spec and the Bridge

The Spec and the Bridge are not written yet. They must state these facts:

1. Lengths: spqr's `hax_lib::ensures` clause, `hdr.len() == 64`, `ek.len() == 1152` and
   `dk.len() == 2400`.
2. Bytes: `dk` is the whole derived buffer, `ek = dk[1152..2304]` and `hdr = dk[2304..2368]`.
3. Derivation: for a fixed function `derive : Array U8 64#usize → Array U8 2400#usize`, the premise
   `∀ seed, FromSeedInst.from_seed seed = Result.ok (derive seed)`. The bridge assumes this. Nothing in the example shows that `derive` is libcrux's key
   generation.
4. Generator: the premise is on `randrngRngInst.rand_coreRngCoreInst.fill_bytes`, for one call
   with 64 bytes. It must state that the call succeeds, returns 64 bytes and has the intended
   distribution. If the returned slice has the wrong length, the extracted
   `Array.from_slice` returns the zero seed. The extracted code of ByteMask, MaskPair and
   OneTimePad has the same behavior. `IdealRng` in `Common/Oracle/Rng.lean` excludes it.
5. Generator state: the theorem must say which outputs it covers: only `Keys`, or also the
   final generator state. `IdealRng` drops the state.

## Bridge approaches

We compared the two bridge approaches on main, as ByteMask uses them. Both apply to
`generate`. Each can prove the byte equalities of item 2 in a separate Spec, as ByteMask's
`Oracle/Spec.lean` does, or inside the bridge, as ByteMask's `Entropy/Bridge.lean` does.
Neither bridge is written yet.

- Oracle (`Common/Oracle/Rng.lean`). The premise `IdealRng` takes only the `fill_bytes` method
  as a `Fill R`. So it applies without change to
  `randrngRngInst.rand_coreRngCoreInst.fill_bytes`, and the unused `CryptoRng` instance does not
  matter. ByteMask writes the program with a constant generator `constRng`. For `generate`,
  this is a constant generator of type `rand.rng.Rng Unit`. The premise drops the final
  generator state. In spqr's protocol code, `generate` and `encaps1` are called in
  different send steps (`src/v1/unchunked/send_ek.rs` and `send_ct.rs`), and each step takes a
  generator from its caller. Some of spqr's tests pass one generator to both, for example the
  round-trip test in `incremental_mlkem768.rs`, and `balanced_healing` in `src/v1.rs`, which
  passes one generator to both parties through `src/test/orchestrator.rs`. A bridge for two calls on one generator is
  one oracle program with a budget of 64 + 32 bytes. These tests use OsRng, which neither
  premise describes (see "Limitations").
- Entropy (ByteMask `Entropy/Bridge.lean`). The premise tracks the final state as
  `statesRng (n - 64)`, so bridges compose call by call. The premise is stated on the
  `rand_core.RngCore` type of the ByteMask extraction, and uses only `fill_bytes`. MlKemGenerate
  can use it through a ByteMask record built from its own instance, or through a copy. A version
  in `Common/` on `Fill R` needs neither.

Both approaches need an addition: the premise on the derivation (item 3), and a Crypto model
that takes `derive` as a parameter. The Crypto model samples 64 uniform bytes, computes
`derive seed` and returns the three slices. This has the shape of ML-KEM.KeyGen in FIPS 203,
which samples `d` and `z` of 32 bytes each. We did not check that libcrux splits the seed as
`d || z`.

## Limitations

- The generator premises are exact equalities. `IdealRng` has a fixed budget `n`. Its doc
  comment states that no generator that expands a seed of `k` bytes satisfies it for a budget
  above `k`. `generate` needs the budget 64. ByteMask draws 1 byte, MaskPair 2 bytes and
  OneTimePad 16 bytes. In ProbSmoke, the caller chooses the buffer length.
- The Entropy premise quantifies over every `n`, not only the bytes that an example draws. For
  each buffer length `n`, the support of `statesRng n` must have at least `256 ^ n` states. So
  a family `statesRng` whose distributions have at most `256 ^ 32` states in their support, as
  for a generator seeded with 32 bytes, fails the premise at `n = 33`, for every example.
- ChaCha20 with a 32-byte seed satisfies neither premise for `generate`, so a bridge under them
  says nothing for it.
- Both premises put all randomness in the generator state, because the Lean model of
  `fill_bytes` is a function of the state and the buffer. OsRng has a zero-sized state and reads
  from the operating system at each call. So this model does not describe OsRng, and neither
  premise holds for it. Another model is open work, for example the random effect of PR #19.
- A weaker premise, where the generator is only indistinguishable from uniform, is open work.
- The derivation is an assumption. A bridge under the premise of item 3 holds for every
  `derive`. It states nothing about libcrux's key generation.
- The example is not the real code. See the next section.

## Differences from the real code

- `generate` has the type parameter `K: FromSeed`, and calls `from_seed::<K>`.
- `KeyPairCompressedBytes::from_seed` calls `K::from_seed`, not libcrux's
  `generate_key_pair_compressed`.
- The sizes are literals: 64, 1152 and 2400.
- The `hax_lib::ensures` clause is not in the Rust code. Item 1 of the obligations lists it.
- libcrux's `generate`, `to_bytes` and `AsRef` are not copied, because spqr's `generate` does not
  use them.

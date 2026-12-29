---
title: "Implementation bridges and RNG models"
date: "17 November 2026"
---

For each development below, this note states where probability enters and which correspondence between an implementation and a cryptographic model is proved.

## Setting

- `P` is an implementation and `M` its specification.
- A *generator* `R` is what the code asks for random bytes: on a request for `n` bytes it returns `n` bytes. The code only sees this interface, so the same code can be run with different generators, written `P^R`.
- `R_U` is the *ideal generator*: each answer is uniform and independent of everything before it. `R_real` is the generator of the running system, such as the one of the operating system.

Probability enters a development in one of three ways, its *kind*:

```text
coins     r ←$ Coins;  y ← P(x; r)     the caller samples r, and P is deterministic
request   y ← P^R(x)                    P asks a generator R, and the proofs take R = R_U
state     s ←$ Init;   y ← P(s, x)     the randomness is in an initial state s, and P is deterministic
```

Each entry has up to four items: the code, how randomness enters, what is proved, and what stays outside the result. The Lean interfaces of 4.1 to 4.3 have no kind: no probability enters them yet. Declarations are linked at pinned revisions, and bracketed numbers refer to the reference list.

## Summary

| | Development | Kind | Proved | Outside the result |
|---|---|---|---|---|
| 1.1 | Jasmin with EasyCrypt | request | none: the interface | OS generator = ideal generator |
| 1.2 | Rejection sampling in Jasmin | request | point probabilities; leakage-freeness | the generator |
| 1.3 | Schnorr in Jasmin | request | equal probabilities, step by step | the generator |
| 1.4 | Compilation of Jasmin's ML-KEM | request | compiler correctness; KEM-IND-CCA advantage preserved | the OS generator; the EasyCrypt proof |
| 1.5 | CryptoVerif to OCaml | request | model and code have equal attack probabilities | a perfect generator |
| 2.1 | Formosa ML-KEM | coins | code against specification; IND-CCA of the specification | the caller's generator; one end-to-end reduction |
| 2.2 | The Last Yard, with SSProve | coins | implementation against abstract scheme | while-loops; assembly |
| 3.1 | HMAC-DRBG, with VST and FCF | state | C code against the FCF generator; nonadaptive security | NIST's initialisation; entropy quality |
| 3.2 | CV2F\* | state | none: the security statements are axioms | the embedding; the reading of the entropy |
| 4.1 | Aeneas | | | a request for random bytes |
| 4.2 | VCV-io Interop | | translations preserve sequencing | a request and its interpretation |
| 4.3 | `runIO` in VCV-io | | none | runtime distribution = ideal distribution |
| 4.4 | bridging-examples | state | extracted function =ᵈ its Crypto program | uniform bytes from a drawn state |

## 1. Request to a generator

### 1.1 Jasmin with EasyCrypt [[1]][r1]

- **Code.** A Jasmin program that requests bytes with [`#randombytes`](https://github.com/jasmin-lang/jasmin/blob/1a54c9292f4de8003a2d3c42ebf51c674ea6ecea/proofs/lang/syscall.v), an external stateful operation.
- **Randomness.** The extracted EasyCrypt program is `P^R`: the module [`M(SC)`](https://github.com/jasmin-lang/jasmin/blob/1a54c9292f4de8003a2d3c42ebf51c674ea6ecea/compiler/src/toEC.ml#L2072-L2073), parameterised by a generator `SC` of interface [`Syscall_t`](https://github.com/jasmin-lang/jasmin/blob/1a54c9292f4de8003a2d3c42ebf51c674ea6ecea/compiler/src/toEC.ml#L2010-L2044). The ideal generator is the default module [`Syscall`](https://github.com/jasmin-lang/jasmin/blob/1a54c9292f4de8003a2d3c42ebf51c674ea6ecea/compiler/src/toEC.ml#L2010-L2044), which samples uniform byte arrays. Both are emitted by [`ec_randombytes`](https://github.com/jasmin-lang/jasmin/blob/1a54c9292f4de8003a2d3c42ebf51c674ea6ecea/compiler/src/toEC.ml#L2010-L2044) in `jasmin2ec`.
- **Proved.** No theorem at this level. Instantiating the program with `Syscall` gives the source requests their ideal probabilistic semantics.
- **Outside.** The executable calls [`__jasmin_syscall_randombytes__`](https://github.com/jasmin-lang/jasmin/blob/1a54c9292f4de8003a2d3c42ebf51c674ea6ecea/compiler/syscall/jasmin_syscall.c), whose linked implementation invokes OS facilities. That this generator agrees with `Syscall` is a separate assumption.

### 1.2 Rejection sampling in Jasmin (CPP 2025) [[3]][r3]

- **Code.** A rejection sampler in Jasmin that calls [`#randombytes`](https://github.com/dfirsov/jasmin-leakage-freeness/blob/e788f8aa99eaffc40e6dcce0ca9331814aed7613/src/bn_rsample.jazz).
- **Randomness.** The extracted program is instantiated with the uniform generator [`Syscall`](https://github.com/dfirsov/jasmin-leakage-freeness/blob/e788f8aa99eaffc40e6dcce0ca9331814aed7613/proof/jasmin_extracts/W64_RejectionSamplingExtract.ec#L27-L46), which supplies the law of the bytes.
- **Proved.** In [`UniformSampling_Concrete.ec`](https://github.com/dfirsov/jasmin-leakage-freeness/blob/e788f8aa99eaffc40e6dcce0ca9331814aed7613/proof/rejection_sampling/UniformSampling_Concrete.ec#L495-L526), [`rsample_aspec`](https://github.com/dfirsov/jasmin-leakage-freeness/blob/e788f8aa99eaffc40e6dcce0ca9331814aed7613/proof/rejection_sampling/UniformSampling_Concrete.ec#L495-L515) relates the extracted sampler to the specification `ASpecFp.rsample`, and [`bn_rsample_pmf`](https://github.com/dfirsov/jasmin-leakage-freeness/blob/e788f8aa99eaffc40e6dcce0ca9331814aed7613/proof/rejection_sampling/UniformSampling_Concrete.ec#L518-L526) gives its exact point probabilities, after decoding machine words as integers. Uniformity of the accepted result is thus proved. Separately, [`bn_rsample1_LF`](https://github.com/dfirsov/jasmin-leakage-freeness/blob/e788f8aa99eaffc40e6dcce0ca9331814aed7613/proof/rejection_sampling/leakage_freeness_prhl/UniformSampling_Concrete_LF.ec#L136-L159) proves leakage-freeness for a sampler with variable running time.

### 1.3 Schnorr in Jasmin [[4]][r4]

- **Code.** The roles of the Schnorr protocol in Jasmin, defined in [`W64_SchnorrProtocol.ec`](https://github.com/dfirsov/jasmin-zk/blob/dd31913a94b10bc773c43acc60c2f47fc933b936/proof/schnorr_protocol/W64_SchnorrProtocol.ec#L1-L9) through [`M(Syscall)`](https://github.com/dfirsov/jasmin-zk/blob/dd31913a94b10bc773c43acc60c2f47fc933b936/proof/schnorr_protocol/W64_SchnorrProtocol.ec#L1-L9), the program with the uniform generator of 1.1.
- **Proved.** In [`W64_Zp_SchnorrCorrespondance.eca`](https://github.com/dfirsov/jasmin-zk/blob/dd31913a94b10bc773c43acc60c2f47fc933b936/proof/schnorr_protocol/W64_Zp_SchnorrCorrespondance.eca#L454-L513), [`commitment_eq`](https://github.com/dfirsov/jasmin-zk/blob/dd31913a94b10bc773c43acc60c2f47fc933b936/proof/schnorr_protocol/W64_Zp_SchnorrCorrespondance.eca#L493-L505) combines the correctness of the sampler and of modular exponentiation, and [`commitment_pr_eq`](https://github.com/dfirsov/jasmin-zk/blob/dd31913a94b10bc773c43acc60c2f47fc933b936/proof/schnorr_protocol/W64_Zp_SchnorrCorrespondance.eca#L508-L513) gives equality of probabilities after decoding. Corresponding results cover the challenge, the response and the verification. They support the proofs of completeness, extractability and zero-knowledge of the protocol, which extends the connection from a sampling routine to a protocol model.

### 1.4 Compilation of Jasmin's ML-KEM [[5]][r5]

- **Code.** Jasmin source and assembly programs, with interaction-tree semantics (revision of August 2026).
- **Randomness.** A request for random bytes is an event of the tree, interpreted by uniform sampling.
- **Proved.** Under safety, stack and pointer conditions, [Theorem 4.1](https://arxiv.org/html/2511.11292v2) proves compiler correctness, and [Theorems 4.2 and 4.5](https://arxiv.org/html/2511.11292v2) preserve the KEM-IND-CCA advantage and the winning probabilities of oracle games. [Corollary 4.4](https://arxiv.org/html/2511.11292v2) applies the result to ML-KEM.
- **Outside.** Corollary 4.4 trusts its connection to the earlier EasyCrypt security proof. The result reaches an assembly model with specified random effects, and the deployed OS generator remains outside the theorem.

### 1.5 CryptoVerif to OCaml [[8]][r8] [[9]][r9]

- **Code.** OCaml-like code generated from a CryptoVerif model. This is the reverse direction, from the security model to the code.
- **Randomness.** The binding [`random="f"`](https://bblanche.gitlabpages.inria.fr/CryptoVerif/manual.pdf) associates a type of the model with a runtime sampler `f`, which is required to realise the distribution of that type.
- **Proved.** [Theorem 8.38](https://bblanche.gitlabpages.inria.fr/publications/CadeBlanchetJCS14.pdf#page=81) of Cadé and Blanchet equates the attack probabilities of the model and of the generated code. The proof of the translation is a manual semantic proof.
- **Outside.** [Assumption A1](https://bblanche.gitlabpages.inria.fr/publications/CadeBlanchetJCS14.pdf#page=3) requires a perfect RNG.

## 2. Explicit coins

### 2.1 Formosa ML-KEM [[2]][r2]

- **Code.** The Libjade implementation of ML-KEM in Jasmin, whose API accepts explicit coins.
- **Randomness.** [`MLKEM_Op.kg`](https://github.com/formosa-crypto/formosa-libjade/blob/90ba5dc4d9da2b6950589c58a52282caa1dbfdfd/proofs/mlkem/spec/properties/MLKEMSecurity.ec#L620-L630) and [`.enc`](https://github.com/formosa-crypto/formosa-libjade/blob/90ba5dc4d9da2b6950589c58a52282caa1dbfdfd/proofs/mlkem/spec/properties/MLKEMSecurity.ec#L650-L659) sample coins from `srand`, then call deterministic `*_derand` procedures.
- **Proved.**
  - *Code against specification.* In [`correctness768.ec`](https://github.com/formosa-crypto/formosa-libjade/blob/90ba5dc4d9da2b6950589c58a52282caa1dbfdfd/proofs/mlkem/avx2/sct/correctness/768/correctness768.ec#L116-L171), [`keygen_correct`](https://github.com/formosa-crypto/formosa-libjade/blob/90ba5dc4d9da2b6950589c58a52282caa1dbfdfd/proofs/mlkem/avx2/sct/correctness/768/correctness768.ec#L116-L133), [`encaps_correct`](https://github.com/formosa-crypto/formosa-libjade/blob/90ba5dc4d9da2b6950589c58a52282caa1dbfdfd/proofs/mlkem/avx2/sct/correctness/768/correctness768.ec#L135-L151) and [`decaps_correct`](https://github.com/formosa-crypto/formosa-libjade/blob/90ba5dc4d9da2b6950589c58a52282caa1dbfdfd/proofs/mlkem/avx2/sct/correctness/768/correctness768.ec#L153-L171) relate the extracted Jasmin to the algorithmic ML-KEM specification, matching representations, supplied coins and return codes.
  - *Specification against model.* In [`MLKEMSecurity.ec`](https://github.com/formosa-crypto/formosa-libjade/blob/90ba5dc4d9da2b6950589c58a52282caa1dbfdfd/proofs/mlkem/spec/properties/MLKEMSecurity.ec), [`kg_bridge`](https://github.com/formosa-crypto/formosa-libjade/blob/90ba5dc4d9da2b6950589c58a52282caa1dbfdfd/proofs/mlkem/spec/properties/MLKEMSecurity.ec#L699-L700), [`enc_bridge`](https://github.com/formosa-crypto/formosa-libjade/blob/90ba5dc4d9da2b6950589c58a52282caa1dbfdfd/proofs/mlkem/spec/properties/MLKEMSecurity.ec#L702-L707) and [`dec_bridge`](https://github.com/formosa-crypto/formosa-libjade/blob/90ba5dc4d9da2b6950589c58a52282caa1dbfdfd/proofs/mlkem/spec/properties/MLKEMSecurity.ec#L709-L715) connect that specification to [`MLKEM_Op(DummyRO)`](https://github.com/formosa-crypto/formosa-libjade/blob/90ba5dc4d9da2b6950589c58a52282caa1dbfdfd/proofs/mlkem/spec/properties/MLKEMSecurity.ec#L693-L715), where [`DummyRO`](https://github.com/formosa-crypto/formosa-libjade/blob/90ba5dc4d9da2b6950589c58a52282caa1dbfdfd/proofs/mlkem/spec/properties/MLKEMSecurity.ec#L693-L697) computes a concrete hash. Encapsulation and decapsulation project away validation flags. Then [`keygen_eq`](https://github.com/formosa-crypto/formosa-libjade/blob/90ba5dc4d9da2b6950589c58a52282caa1dbfdfd/proofs/mlkem/spec/properties/MLKEMSecurity.ec#L956-L987), [`enc_eq`](https://github.com/formosa-crypto/formosa-libjade/blob/90ba5dc4d9da2b6950589c58a52282caa1dbfdfd/proofs/mlkem/spec/properties/MLKEMSecurity.ec#L989-L1006) and [`dec_eq`](https://github.com/formosa-crypto/formosa-libjade/blob/90ba5dc4d9da2b6950589c58a52282caa1dbfdfd/proofs/mlkem/spec/properties/MLKEMSecurity.ec#L1009-L1037) relate the random-oracle model to the abstract Fujisaki-Okamoto construction.
  - *Security.* [`mlkem768_secure`](https://github.com/formosa-crypto/formosa-libjade/blob/90ba5dc4d9da2b6950589c58a52282caa1dbfdfd/proofs/mlkem/spec/properties/Security768.ec#L54-L148) states the resulting IND-CCA bound, at the level of the specification.
- **Outside.** The caller's RNG contract, which stays separate from the code correspondence. The assurance metadata labels the implementation [`functional`](https://github.com/formosa-crypto/formosa-libjade/blob/90ba5dc4d9da2b6950589c58a52282caa1dbfdfd/docs/assurance.md): correctness and specification security are proved separately, without a consolidated implementation-security reduction.

### 2.2 The Last Yard, with SSProve (CPP 2024) [[7]][r7]

- **Code.** Jasmin implementations translated to SSProve.
- **Randomness.** Sampling occurs in wrappers around deterministic kernels: [`JOTP`](https://cpv.au.dk/pdfs/2024-cpp-last-yard-final.pdf) samples a key before calling the translated XOR, and [`JPRF_real`](https://cpv.au.dk/pdfs/2024-cpp-last-yard-final.pdf#page=12) supplies a random nonce to the encryption computation.
- **Proved.** The translation from Jasmin to SSProve is correct, and translated implementations are related to Hacspec specifications. [`JOTP_OTP_perf_ind`](https://cpv.au.dk/pdfs/2024-cpp-last-yard-final.pdf#page=5) equates the implementation-based and the abstract one-time-pad games. For the encryption example, [`JPRF_perf_ind`](https://cpv.au.dk/pdfs/2024-cpp-last-yard-final.pdf#page=12) and [`CPRF_perf_ind`](https://cpv.au.dk/pdfs/2024-cpp-last-yard-final.pdf#page=12) connect the translated implementation to the abstract scheme, under state-separation conditions.
- **Outside.** The translation excludes while-loops, and the probabilistic transfer to assembly is outside the result.

## 3. Distribution on an initial state

### 3.1 HMAC-DRBG of mbedTLS, with VST and FCF [[6]][r6]

- **Code.** The C code of HMAC-DRBG in mbedTLS, verified with VST against a functional model of the generator.
- **Randomness.** [`Instantiate`](https://github.com/PrincetonUniversity/VST/blob/c082fe210ec501219abe52b9d0f25541d7c97e59/hmacdrbg/HMAC_DRBG_nonadaptive_result.v) samples the initial key and state uniformly.
- **Proved.** [`mbedtls_generate_Bridge`](https://github.com/PrincetonUniversity/VST/blob/c082fe210ec501219abe52b9d0f25541d7c97e59/hmacdrbg/HMAC256_DRBG_bridge_to_FCF.v#L648-L674) connects the functional model to the FCF core: it matches output bytes and updated state, under successful-call, block-length and no-reseed conditions, with prediction resistance disabled. [`Refactored`](https://github.com/PrincetonUniversity/VST/blob/c082fe210ec501219abe52b9d0f25541d7c97e59/hmacdrbg/HMAC256_DRBG_bridge_to_FCF.v#L680-L687) identifies the core with FCF's [`Generate`](https://github.com/PrincetonUniversity/VST/blob/c082fe210ec501219abe52b9d0f25541d7c97e59/hmacdrbg/HMAC_DRBG_nonadaptive_result.v). [`HMAC_DRBG_PRG_NA_true`](https://github.com/PrincetonUniversity/VST/blob/c082fe210ec501219abe52b9d0f25541d7c97e59/hmacdrbg/HMAC_DRBG_nonadaptive_result.v) proves security for nonadaptive requests.
- **Outside.** This experiment differs from NIST's actual initialisation procedure. The separate entropy-stream model includes failure and supplies no entropy-quality theorem.

### 3.2 CV2F\* [[10]][r10]

- **Code.** F\* code generated from a CryptoVerif model.
- **Randomness.** A pure interface [`rand_T : entropy -> entropy * T`](https://bblanche.gitlabpages.inria.fr/publications/BlanchetFromherzetalCCS26.pdf). [`call_with_entropy`](https://bblanche.gitlabpages.inria.fr/publications/BlanchetFromherzetalCCS26.pdf) threads this abstract state through the generated code, which exposes the successive uses of the generator.
- **Proved.** No probabilistic statement in F\*: the security statements of CryptoVerif become F\* axioms, and their probability bounds remain in the external application theorem.
- **Outside.** The embedding is trusted. The probabilistic interpretation of the entropy comes from the model and the binding contract.

## 4. Rust and Lean

### 4.1 Aeneas [[11]][r11]

- **Code.** A Rust function extracted to Lean, of type [`Result`](https://github.com/AeneasVerif/aeneas/blob/1dc8ad31b1b062a77c50e29144a6c7bba955fa09/backends/lean/Aeneas/Std/Primitives.lean#L51-L90), which is [`ITree RustEffect`](https://github.com/AeneasVerif/aeneas/blob/1dc8ad31b1b062a77c50e29144a6c7bba955fa09/backends/lean/Aeneas/Std/Primitives.lean#L51-L90) at the inspected upstream revision.
- **Randomness.** None: the effect signature contains failure and no request for random bytes.

### 4.2 VCV-io Interop [[12]][r12]

- **Proved.** Structure only. [`toPolyFun_bind`](https://github.com/Verified-zkEVM/VCVio/blob/cffdd70e31c18c6aaf5ff008c84b19c203fdc26d/Interop/Aeneas/ITree.lean) proves that the generic translation of interaction trees preserves sequencing, and [`toPolyFunHom`](https://github.com/Verified-zkEVM/VCVio/blob/cffdd70e31c18c6aaf5ff008c84b19c203fdc26d/Interop/Aeneas/ITree.lean) packages it as a monad morphism: such a map can transport a request for random bytes once the source signature contains one. Separately, [`liftRustM`](https://github.com/Verified-zkEVM/VCVio/blob/cffdd70e31c18c6aaf5ff008c84b19c203fdc26d/Interop/Rust/RustM.lean#L54-L60) embeds return, failure and divergence into [`RustOracleComp`](https://github.com/Verified-zkEVM/VCVio/blob/cffdd70e31c18c6aaf5ff008c84b19c203fdc26d/Interop/Rust/Common.lean) without making oracle queries, and [`liftRustM_bind`](https://github.com/Verified-zkEVM/VCVio/blob/cffdd70e31c18c6aaf5ff008c84b19c203fdc26d/Interop/Rust/RustM.lean) proves its compatibility with sequencing.
- **Outside.** These are connections between computation types. Assigning a probability to an extracted call of the generator still requires an identified request and its interpretation. The inspected Interop depends on an Aeneas fork that uses [`RustM`](https://github.com/Verified-zkEVM/VCVio/blob/cffdd70e31c18c6aaf5ff008c84b19c203fdc26d/Interop/lake-manifest.json), to be distinguished from the upstream `Result` of 4.1.

### 4.3 `runIO` in VCV-io [[13]][r13]

- **Code.** [`OracleComp.runIO`](https://github.com/Verified-zkEVM/VCVio/blob/cffdd70e31c18c6aaf5ff008c84b19c203fdc26d/VCVio/OracleComp/RunIO.lean#L24-L29) executes an existing `ProbComp` by answering its uniform queries through Lean's [`IO.rand`](https://github.com/leanprover/lean4/blob/v4.35.0/src/Init/Data/Random.lean). It is an execution interpreter, whereas extraction and Interop concern the connection to source computations.
- **Proved.** No equality between the runtime and the ideal distributions.
- **Outside.** Lean 4.35.0 uses a stateful [`StdGen`](https://github.com/leanprover/lean4/blob/v4.35.0/src/Init/Data/Random.lean), and its range conversion permits bias. This execution path needs a separate argument about the generator before it can realise the ideal semantics used in a security theorem.

### 4.4 bridging-examples

- **Code.** A Rust function that takes its generator as a parameter, such as [`mask<R: RngCore>(rng: &mut R, value: u8)`](https://github.com/Beneficial-AI-Foundation/bridging-examples/blob/9aef1d540d94d5d169d93502319301c3f6e17fd7/BridgingExamples/ByteMask/rust/src/lib.rs#L6), extracted by Aeneas to a deterministic function of the generator state `rng`.
- **Randomness.** The state is drawn: `rng ← initial` in the Oracle bridges, `rng ← states n` in the Entropy bridges.
- **Proved.** For a drawn state, the extracted function has the distribution of its Crypto program: `mask_bridge`, in the [Oracle](https://github.com/Beneficial-AI-Foundation/bridging-examples/blob/9aef1d540d94d5d169d93502319301c3f6e17fd7/BridgingExamples/ByteMask/Oracle/Bridge.lean#L30) and the [Entropy](https://github.com/Beneficial-AI-Foundation/bridging-examples/blob/9aef1d540d94d5d169d93502319301c3f6e17fd7/BridgingExamples/ByteMask/Entropy/Bridge.lean#L29) form. The Entropy form also gives the distribution of the next state.
- **Outside.** Two assumptions on `fill_bytes`: [`fill_bytes_spec`](https://github.com/Beneficial-AI-Foundation/bridging-examples/blob/9aef1d540d94d5d169d93502319301c3f6e17fd7/BridgingExamples/ByteMask/Spec.lean#L13) (if it succeeds, the returned buffer has the length of the given one) and `fill_bytes_bridge` ([Oracle](https://github.com/Beneficial-AI-Foundation/bridging-examples/blob/9aef1d540d94d5d169d93502319301c3f6e17fd7/BridgingExamples/ByteMask/Oracle/Bridge.lean#L17), [Entropy](https://github.com/Beneficial-AI-Foundation/bridging-examples/blob/9aef1d540d94d5d169d93502319301c3f6e17fd7/BridgingExamples/ByteMask/Entropy/Bridge.lean#L15): from a drawn state, within a byte budget, the returned bytes are uniform).

## 5. From the ideal generator to the real one

This is a general transfer argument, not a theorem asserted for each development above. It separates the replacement of the generator from the correspondence between implementation and specification.

**Setting.**

- `A` is an adversary against the implementation, and `A†` its translation to the specification. The translation is independent of the hidden bit `b`.
- `G_b(X, R, A)` is the game with hidden bit `b ∈ {0, 1}`, played by `A` against `X` with generator `R`.
- `M` may sample internally in place of calling a generator.

```text
p_b^real  := Pr[G_b(P, R_real, A) = 1]
p_b^ideal := Pr[G_b(P, R_U, A) = 1]
q_b^spec  := Pr[G_b(M, R_U, A†) = 1]
```

These are unconditional probabilities for complete adaptive experiments, with errors and nontermination accounted for.

**Statement.** Assume that, for each `b`,

```text
|p_b^real − p_b^ideal| ≤ ρ_b      replacing the generator
|p_b^ideal − q_b^spec| ≤ η_b      correspondence under the ideal generator
```

Then, with the advantage `Adv := |p_1 − p_0|`, the triangle inequality gives

```text
Adv_real(A) ≤ Adv_spec(A†) + ρ_0 + ρ_1 + η_0 + η_1
```

- An exact correspondence gives `η_0 = η_1 = 0`.
- If both comparisons of generators are bounded by `ρ`, the additional term is at most `2ρ`. The coefficient depends on the advantage convention and on the actual reduction.
- A trusted extraction step remains a premise of the correspondence: an unverified translator does not acquire a numerical error bound.
- Concrete security also accounts for the time, queries and data used by `A†` and by the distinguishers of the generators.

## 6. The contract of the generator [[14]][r14]

- **Ideal generator `R_U`.** The next `n` bytes are uniform conditional on `n` and on the complete prior history of the experiment, including earlier random choices and states.
- **Real generator `R_real`.** The comparison with `R_U` covers the interaction that the game permits: repeated requests, relevant state exposure or reseeding, and observable failures. A computational indistinguishability assumption can supply the bounds `ρ_b`, and uniform marginal outputs alone are insufficient.
- **Rust.** [`OsRng`](https://docs.rs/rand_core/0.6.4/rand_core/struct.OsRng.html) delegates to platform services through [`getrandom`](https://docs.rs/getrandom/0.3.4/getrandom/), whose documentation assumes cryptographically secure system randomness. The source version and the platform determine the concrete interface being modelled.

## References and precise locations

Repository links fix the inspected revisions. Papers and source declarations were inspected; proof builds were not rerun.

**[1] Jasmin syscall semantics and EasyCrypt extraction.** `jasmin-lang/jasmin`, revision `1a54c9292f4de8003a2d3c42ebf51c674ea6ecea`. [`syscall.v`](https://github.com/jasmin-lang/jasmin/blob/1a54c9292f4de8003a2d3c42ebf51c674ea6ecea/proofs/lang/syscall.v), `get_random`; [`toEC.ml`][r1], `ec_randombytes`, lines 2010-2044; [runtime provider](https://github.com/jasmin-lang/jasmin/blob/1a54c9292f4de8003a2d3c42ebf51c674ea6ecea/compiler/syscall/jasmin_syscall.c).

**[2] Formosa ML-KEM.** `formosa-crypto/formosa-libjade`, revision `90ba5dc4d9da2b6950589c58a52282caa1dbfdfd`. [`correctness768.ec`][r2], lines 116-171: implementation correspondences. [`MLKEMSecurity.ec`, lines 620-658](https://github.com/formosa-crypto/formosa-libjade/blob/90ba5dc4d9da2b6950589c58a52282caa1dbfdfd/proofs/mlkem/spec/properties/MLKEMSecurity.ec#L620-L658): coin sampling; [lines 693-715](https://github.com/formosa-crypto/formosa-libjade/blob/90ba5dc4d9da2b6950589c58a52282caa1dbfdfd/proofs/mlkem/spec/properties/MLKEMSecurity.ec#L693-L715): `DummyRO` and `*_bridge`; [lines 956-1037](https://github.com/formosa-crypto/formosa-libjade/blob/90ba5dc4d9da2b6950589c58a52282caa1dbfdfd/proofs/mlkem/spec/properties/MLKEMSecurity.ec#L956-L1037): Fujisaki-Okamoto correspondences. [`Security768.ec`, lines 54-148](https://github.com/formosa-crypto/formosa-libjade/blob/90ba5dc4d9da2b6950589c58a52282caa1dbfdfd/proofs/mlkem/spec/properties/Security768.ec#L54-L148): `mlkem768_secure`. [Assurance categories](https://github.com/formosa-crypto/formosa-libjade/blob/90ba5dc4d9da2b6950589c58a52282caa1dbfdfd/docs/assurance.md) and [ML-KEM-768 metadata](https://github.com/formosa-crypto/formosa-libjade/blob/90ba5dc4d9da2b6950589c58a52282caa1dbfdfd/src/mlkem/avx2/sct/768/meta.toml). Historical account: *Formally verifying Kyber*, [Episode IV, §3.1](https://cryptojedi.org/papers/hakyber-20230424.pdf) and [Episode V, §§6-7](https://cryptojedi.org/papers/hakyberv-20240529.pdf).

**[3] Rejection sampling and leakage.** Almeida, Firsov, Oliveira, and Unruh, *Leakage-Free Probabilistic Jasmin Programs*, CPP 2025. [Paper and project](https://firsov.ee/leakages/). Artifact revision `e788f8aa99eaffc40e6dcce0ca9331814aed7613`: [`bn_rsample.jazz`](https://github.com/dfirsov/jasmin-leakage-freeness/blob/e788f8aa99eaffc40e6dcce0ca9331814aed7613/src/bn_rsample.jazz); [extracted `Syscall`, lines 27-46](https://github.com/dfirsov/jasmin-leakage-freeness/blob/e788f8aa99eaffc40e6dcce0ca9331814aed7613/proof/jasmin_extracts/W64_RejectionSamplingExtract.ec#L27-L46); [`UniformSampling_Concrete.ec`][r3], lines 495-525, `rsample_aspec` and `bn_rsample_pmf`; [leakage theorem, lines 136-159](https://github.com/dfirsov/jasmin-leakage-freeness/blob/e788f8aa99eaffc40e6dcce0ca9331814aed7613/proof/rejection_sampling/leakage_freeness_prhl/UniformSampling_Concrete_LF.ec#L136-L159).

**[4] Schnorr in Jasmin.** Almeida, Firsov, Oliveira, and Unruh, *Schnorr protocol in Jasmin*. [Paper and project](https://firsov.ee/schnorr-in-jasmin/). Artifact revision `dd31913a94b10bc773c43acc60c2f47fc933b936`: [protocol instantiation](https://github.com/dfirsov/jasmin-zk/blob/dd31913a94b10bc773c43acc60c2f47fc933b936/proof/schnorr_protocol/W64_SchnorrProtocol.ec#L1-L9); [uniform handler](https://github.com/dfirsov/jasmin-zk/blob/dd31913a94b10bc773c43acc60c2f47fc933b936/proof/jasmin_extracts/W64_SchnorrExtract.ec#L142-L161); [`W64_Zp_SchnorrCorrespondance.eca`][r4], especially `commitment_eq` and `commitment_pr_eq`, lines 493-513. Completeness, extractability, and zero-knowledge files are in the same `proof/schnorr_protocol` directory.

**[5] Probabilistic compiler preservation.** Arranz-Olmos, Barthe, Blatter, Grégoire, Laporte, and Torrini, *KEM-IND-CCA-Preserving Compilation of Jasmin's ML-KEM*, [arXiv:2511.11292v2][r5], 16 August 2026. Random-event semantics: §§2.3 and 3.2; assembly: §3.4; preservation: Theorems 4.1, 4.2, 4.5; ML-KEM: Corollary 4.4. This is the expanded 2026 revision.

**[6] VST/FCF HMAC-DRBG.** Ye et al., *Verified Correctness and Security of mbedTLS HMAC-DRBG*, CCS 2017. [Paper](https://arxiv.org/pdf/1708.08542), especially §7 on initialisation. VST revision `c082fe210ec501219abe52b9d0f25541d7c97e59`: [`HMAC256_DRBG_bridge_to_FCF.v`][r6], lines 648-687, `mbedtls_generate_Bridge` and `Refactored`; [`HMAC_DRBG_nonadaptive_result.v`](https://github.com/PrincetonUniversity/VST/blob/c082fe210ec501219abe52b9d0f25541d7c97e59/hmacdrbg/HMAC_DRBG_nonadaptive_result.v), `Instantiate`, `Generate`, `HMAC_DRBG_PRG_NA_true`; [`entropy.v`](https://github.com/PrincetonUniversity/VST/blob/c082fe210ec501219abe52b9d0f25541d7c97e59/hmacdrbg/entropy.v), `OPTIONAL_ENTROPY`.

**[7] The Last Yard.** Haselwarter et al., *The Last Yard: Foundational End-to-End Verification of High-Speed Cryptography*, CPP 2024. [Authors' PDF][r7]. §2.1: assembly scope; §2.2.5: `JOTP_OTP_perf_ind`; §§5.3-5.4: translation correctness; §6: `JPRF_real`, `JPRF_perf_ind`, and `CPRF_perf_ind`.

**[8] CryptoVerif to OCaml.** Cadé and Blanchet, *Proved Generation of Implementations from Computationally Secure Protocol Specifications*, Journal of Computer Security 23(3), 331-402, 2015. [Authors' extended PDF][r8]. Assumption A1: printed p. 3; Theorem 8.38: §8.4.3, printed p. 81. The theorem numbering refers to this extended version.

**[9] CryptoVerif RNG bindings.** *CryptoVerif User Manual*, 7 September 2026. [Manual][r9], §9.3: `random="f"` and its distribution contract; §10.4: F\* entropy interface.

**[10] CV2F\*.** Blanchet, Fromherz, Jacomme, Lipp, and Mera, *CV2F\*: Combining CryptoVerif and F\* for Proving Security of Protocol Implementations*, CCS 2026. [Authors' PDF][r10]. §1: trusted embedding; §3.2.1: `rand_T` and `call_with_entropy`; §3.3: exported security axioms; §4.3, Theorem 1: application-level probability bounds.

**[11] Aeneas computation type.** Upstream revision `1dc8ad31b1b062a77c50e29144a6c7bba955fa09`, [`Primitives.lean`][r11], `RustEffect.Input`, `RustEffect.Output`, and `Result`, around lines 51-90.

**[12] VCV-io Interop.** Revision `cffdd70e31c18c6aaf5ff008c84b19c203fdc26d`. [`Interop/Aeneas/ITree.lean`][r12]: `toPolyFun`, `toPolyFun_bind`, `toPolyFunHom`. [`Interop/Rust/RustM.lean`](https://github.com/Verified-zkEVM/VCVio/blob/cffdd70e31c18c6aaf5ff008c84b19c203fdc26d/Interop/Rust/RustM.lean): `liftRustM`, `liftRustM_bind`. The [manifest](https://github.com/Verified-zkEVM/VCVio/blob/cffdd70e31c18c6aaf5ff008c84b19c203fdc26d/Interop/lake-manifest.json) pins `pereq-dev/aeneas` at `2b9e3ea4662b48c19262be759dbb704f20c24364`.

**[13] Executable VCV-io interpretation.** Same VCV-io revision, [`VCVio/OracleComp/RunIO.lean`][r13], lines 24-29, `OracleComp.runIO`. Lean v4.35.0, [`Init/Data/Random.lean`](https://github.com/leanprover/lean4/blob/v4.35.0/src/Init/Data/Random.lean): `randNat`, `IO.stdGenRef`, and `IO.rand`.

**[14] OS randomness interface.** [`rand_core` 0.6.4, `OsRng`](https://docs.rs/rand_core/0.6.4/rand_core/struct.OsRng.html), and [`getrandom` 0.3.4][r14], including the system-randomness assumption, supported targets, and failure behaviour.

[r1]: https://github.com/jasmin-lang/jasmin/blob/1a54c9292f4de8003a2d3c42ebf51c674ea6ecea/compiler/src/toEC.ml#L2010-L2044
[r2]: https://github.com/formosa-crypto/formosa-libjade/blob/90ba5dc4d9da2b6950589c58a52282caa1dbfdfd/proofs/mlkem/avx2/sct/correctness/768/correctness768.ec#L116-L171
[r3]: https://github.com/dfirsov/jasmin-leakage-freeness/blob/e788f8aa99eaffc40e6dcce0ca9331814aed7613/proof/rejection_sampling/UniformSampling_Concrete.ec#L495-L525
[r4]: https://github.com/dfirsov/jasmin-zk/blob/dd31913a94b10bc773c43acc60c2f47fc933b936/proof/schnorr_protocol/W64_Zp_SchnorrCorrespondance.eca#L454-L513
[r5]: https://arxiv.org/html/2511.11292v2
[r6]: https://github.com/PrincetonUniversity/VST/blob/c082fe210ec501219abe52b9d0f25541d7c97e59/hmacdrbg/HMAC256_DRBG_bridge_to_FCF.v#L648-L687
[r7]: https://cpv.au.dk/pdfs/2024-cpp-last-yard-final.pdf
[r8]: https://bblanche.gitlabpages.inria.fr/publications/CadeBlanchetJCS14.pdf
[r9]: https://bblanche.gitlabpages.inria.fr/CryptoVerif/manual.pdf
[r10]: https://bblanche.gitlabpages.inria.fr/publications/BlanchetFromherzetalCCS26.pdf
[r11]: https://github.com/AeneasVerif/aeneas/blob/1dc8ad31b1b062a77c50e29144a6c7bba955fa09/backends/lean/Aeneas/Std/Primitives.lean
[r12]: https://github.com/Verified-zkEVM/VCVio/blob/cffdd70e31c18c6aaf5ff008c84b19c203fdc26d/Interop/Aeneas/ITree.lean
[r13]: https://github.com/Verified-zkEVM/VCVio/blob/cffdd70e31c18c6aaf5ff008c84b19c203fdc26d/VCVio/OracleComp/RunIO.lean#L24-L29
[r14]: https://docs.rs/getrandom/0.3.4/getrandom/

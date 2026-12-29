---
title: "Implementation bridges and RNG models"
date: "17 November 2026"
---

Projects that connect code to a cryptographic model bring in randomness in one of three ways: the caller passes random bytes to the code (coins), the code asks a generator (request), or the randomness is in an initial state (state).

| Project | Randomness | What is proved |
|---|---|---|
| Jasmin with EasyCrypt [[1]][r1] | request | nothing: it defines the interface |
| Rejection sampling in Jasmin [[3]][r3] | request | the sampler is uniform |
| Schnorr in Jasmin [[4]][r4] | request | same probabilities as the specification |
| Compilation of Jasmin's ML-KEM [[5]][r5] | request | compilation preserves the KEM-IND-CCA advantage |
| CryptoVerif to OCaml [[8]][r8] [[9]][r9] | request | same attack probabilities as the model |
| Formosa ML-KEM [[2]][r2] | coins | the code matches a specification with an IND-CCA bound |
| The Last Yard, with SSProve [[7]][r7] | coins | the code matches the abstract scheme |
| HMAC-DRBG, with VST and FCF [[6]][r6] | state | the C code matches a generator secure for nonadaptive requests |
| CV2F\* [[10]][r10] | state | nothing: the security statements are axioms |
| Aeneas [[11]][r11] | none | nothing: extracted code cannot ask for random bytes |
| VCV-io Interop [[12]][r12] | none | translations preserve sequencing |
| `runIO` in VCV-io [[13]][r13] | none | nothing |
| bridging-examples | state | the code has the distribution of its Crypto program |

Every theorem here takes an ideal generator. That the real one behaves like it is a separate assumption [[14]][r14].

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

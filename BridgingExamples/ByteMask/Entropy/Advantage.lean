import BridgingExamples.ByteMask.Entropy.Bridge
import VCVio.OracleComp.EvalDist.Measure

/-!
# A computational version of the Entropy premise

`fill_bytes_assumption` in `Bridge.lean` is an exact equality. This file replaces it with an
advantage bound, `fill_bytes_comp_assumption`, and proves the bridge for `mask` under it
(`mask_comp_bridge`).

The premise keeps the final generator state visible to the test, so bridges compose call by call.
This is also its limit. If the state after a call determines the bytes of that call, then one
test has advantage at least `1 - 1 / 256 ^ k` for a buffer of `k` bytes
(`comp_assumption_lower_bound`). ChaCha20Rng is such a generator: its state holds the key, the
block counter and the buffer of the current key stream block. So the premise holds for
ChaCha20Rng only with `ε` close to `1`, and the Oracle approach (`Common/Oracle/Advantage.lean`)
is the one to use for seeded generators.
-/

namespace byte_mask.Entropy.Bridge

open Aeneas Aeneas.Std BridgingExamples OracleComp ENNReal

/-- The real experiment of one call: draw a state from `statesRng n`, call `fill_bytes` on
`buffer`, and give the result to `T`. -/
def fillReal {R : Type} (rngCore : rand_core.RngCore R) (statesRng : ℕ → ProbComp R) (n : ℕ)
    (buffer : Slice U8) (T : Result (R × Slice U8) → ProbComp Bool) : ProbComp Bool := do
  let stateRng ← statesRng n
  T (rngCore.fill_bytes stateRng buffer)

/-- The ideal experiment of one call: fill `buffer` with uniform bytes, draw a fresh state from
`statesRng n'`, and give both to `T`. -/
def fillIdeal {R : Type} (statesRng : ℕ → ProbComp R) (n : ℕ) (buffer : Slice U8)
    (T : Result (R × Slice U8) → ProbComp Bool) : ProbComp Bool := do
  let (n', filled) ← Crypto.fill_bytes n buffer
  let stateRng ← statesRng n'
  T (Result.ok (stateRng, filled))

/-- Computational Entropy premise: for all `n` and every buffer of length `k ≤ n`, every test `T`
in the class `C` tells the real call from the ideal call with advantage at most `ε`. The test
sees the result of `fill_bytes`, final state included. `fill_bytes_assumption` gives the premise
with `ε = 0` for every class. -/
def fill_bytes_comp_assumption {R : Type} (rngCore : rand_core.RngCore R)
    (statesRng : ℕ → ProbComp R) (C : (Result (R × Slice U8) → ProbComp Bool) → Prop)
    (ε : ℝ≥0∞) : Prop :=
  ∀ (n : ℕ) (buffer : Slice U8), buffer.length ≤ n →
    ∀ T, C T → 𝒟[fillReal rngCore statesRng n buffer T].boolDist
      𝒟[fillIdeal statesRng n buffer T] ≤ ε

/-- The exact premise gives the computational premise with `ε = 0`. -/
theorem comp_assumption_of_assumption {R : Type} {rngCore : rand_core.RngCore R}
    {statesRng : ℕ → ProbComp R} (h : fill_bytes_assumption rngCore statesRng)
    (C : (Result (R × Slice U8) → ProbComp Bool) → Prop) :
    fill_bytes_comp_assumption rngCore statesRng C 0 := by
  intro n buffer hb T _
  have e : fillReal rngCore statesRng n buffer T =ᵈ fillIdeal statesRng n buffer T := by
    have := (h n buffer hb).bind_left T
    simpa [fillReal, fillIdeal, bind_assoc] using this
  rw [e.evalDist_eq]
  exact (MeasureTheory.Measure.boolDist_self _).le

/-- The one-byte buffer that `mask` passes to `fill_bytes`. -/
def maskBuffer : Slice U8 := (Array.repeat 1#usize 0#u8).to_slice

/-- The rest of `mask` after `fill_bytes`: read the pad from the filled buffer and mask `value`. -/
def maskRest {R : Type} (value : U8) (x : Result (R × Slice U8)) : Result ((U8 × U8) × R) :=
  x >>= fun filled =>
    (Array.index_usize (Array.from_slice (Array.repeat 1#usize 0#u8) filled.2) 0#usize)
      >>= fun pad => Result.ok ((pad, value ^^^ pad), filled.1)

/-- Bridge theorem under the computational premise. If `1 ≤ n` and the test `T ∘ maskRest value`
is in the class `C`, then `T` tells `byte_mask.mask`, from a state drawn from `statesRng n`, from
`Crypto.mask n` followed by a fresh state, with advantage at most `ε`. -/
theorem mask_comp_bridge {R : Type} (rngCore : rand_core.RngCore R) (statesRng : ℕ → ProbComp R)
    {C : (Result (R × Slice U8) → ProbComp Bool) → Prop} {ε : ℝ≥0∞}
    (h : fill_bytes_comp_assumption rngCore statesRng C ε) (value : U8) (n : ℕ) (hn : 1 ≤ n)
    (T : Result ((U8 × U8) × R) → ProbComp Bool) (hT : C (T ∘ maskRest value)) :
    𝒟[do let stateRng ← statesRng n
         T (byte_mask.mask rngCore stateRng value)].boolDist
      𝒟[do let (masked, n') ← Crypto.mask n value
           let stateRng ← statesRng n'
           T (Result.ok (masked, stateRng))] ≤ ε := by
  have hlen : maskBuffer.length = 1 := by rw [maskBuffer, Array.length_to_slice]; rfl
  have hreal : (do let stateRng ← statesRng n
                   T (byte_mask.mask rngCore stateRng value)) =
      fillReal rngCore statesRng n maskBuffer (T ∘ maskRest value) := by
    simp only [fillReal, Function.comp_apply]
    congr 1
    funext stateRng
    congr 1
    simp only [mask, lift, Array.to_slice_mut, Aeneas.Std.bind_ok, uncurry_eq, maskRest,
      maskBuffer]
    rfl
  have hideal : fillIdeal statesRng n maskBuffer (T ∘ maskRest value) =
      (do let (masked, n') ← Crypto.mask n value
          let stateRng ← statesRng n'
          T (Result.ok (masked, stateRng))) := by
    simp only [fillIdeal, Crypto.mask, Crypto.fill_bytes, bind_assoc, pure_bind,
      Function.comp_apply, maskRest, maskBuffer]
    congr 1
    funext bytes
    obtain ⟨list, hlist⟩ := bytes
    have hlist1 := hlist
    have hlen0 : (Array.repeat 1#usize 0#u8).to_slice.length = 1 := hlen
    rw [hlen0] at hlist1
    match list, hlist1 with
    | [byte], _ => simp [Array.from_slice, Array.index_usize, sliceOfVector]
  rw [hreal, ← hideal]
  exact h n maskBuffer (by rw [hlen]; exact hn) _ hT

/-! ## The limit: a state that reveals the last output -/

/-- The test that checks whether `recover k` applied to the final state gives back the `k` filled
bytes. -/
noncomputable def recoverTest {R : Type} (recover : ℕ → R → List U8) (k : ℕ)
    (x : Result (R × Slice U8)) : ProbComp Bool :=
  open Classical in
  pure (decide (∃ stateRng filled, x = Result.ok (stateRng, filled) ∧
    recover k stateRng = filled.val))

theorem recoverTest_ok {R : Type} (recover : ℕ → R → List U8) (k : ℕ) (stateRng : R)
    (filled : Slice U8) :
    recoverTest recover k (Result.ok (stateRng, filled)) =
      pure (decide (recover k stateRng = filled.val)) := by
  simp [recoverTest, Result.ok_injective.eq_iff]

/-- If the state after a call determines the bytes of the call, through `recover`, and
`fill_bytes` succeeds on `buffer` from every state of `statesRng n`, then `recoverTest` has
advantage at least `1 - 1 / 256 ^ k` against the computational premise for a buffer of `k`
bytes. The real call passes the test with probability one. The ideal call passes it with
probability at most `1 / 256 ^ k`, because the fresh state is independent of the uniform
bytes. -/
theorem comp_assumption_lower_bound {R : Type} (rngCore : rand_core.RngCore R)
    (statesRng : ℕ → ProbComp R) (recover : ℕ → R → List U8)
    (hrec : ∀ s (buffer : Slice U8) s' filled,
      rngCore.fill_bytes s buffer = Result.ok (s', filled) → recover buffer.length s' = filled.val)
    (n : ℕ) (buffer : Slice U8)
    (hok : ∀ s ∈ support (statesRng n), ∃ s' filled,
      rngCore.fill_bytes s buffer = Result.ok (s', filled)) :
    1 ≤ 1 / 256 ^ buffer.length +
      𝒟[fillReal rngCore statesRng n buffer (recoverTest recover buffer.length)].boolDist
        𝒟[fillIdeal statesRng n buffer (recoverTest recover buffer.length)] := by
  classical
  let : Fintype U8 := Fintype.ofEquiv _ byteEquiv.symm
  set k := buffer.length
  set T := recoverTest recover k
  -- Probability of `true` as the mass of `{true}`.
  have hmass : ∀ mx : ProbComp Bool, 𝒟[mx] {true} = Pr{let b ← mx}[b = true] := fun mx => by
    rw [prEvent_eq_evalDist mx _ measurable_from_top]
    rfl
  -- The real call passes the test.
  have hreal : Pr{let b ← fillReal rngCore statesRng n buffer T}[b = true] = 1 := by
    refine prEvent_eq_one_of_forall_mem_support _ _ fun b hb => ?_
    simp only [fillReal, support_bind, Set.mem_iUnion] at hb
    obtain ⟨s, hs, hb⟩ := hb
    obtain ⟨s', filled, hf⟩ := hok s hs
    have hr : recover k s' = filled.val := hrec s buffer s' filled hf
    simp only [hf, T, recoverTest_ok] at hb
    simpa [hr] using hb
  -- The ideal call passes it with probability at most `1 / 256 ^ k`.
  have hideal : Pr{let b ← fillIdeal statesRng n buffer T}[b = true] ≤ 1 / 256 ^ k := by
    have e : fillIdeal statesRng n buffer T =ᵈ
        (do let s ← statesRng (n - k)
            let bytes ← $ᵗ (List.Vector U8 k)
            pure (decide (recover k s = bytes.val))) := by
      have e0 : fillIdeal statesRng n buffer T =
          (do let bytes ← $ᵗ (List.Vector U8 k)
              let s ← statesRng (n - k)
              pure (decide (recover k s = bytes.val))) := by
        simp [fillIdeal, Crypto.fill_bytes, T, recoverTest_ok, k]
      rw [e0]
      exact OracleComp.EvalDistEq.bind_bind_swap _ _ _
    rw [show Pr{let b ← fillIdeal statesRng n buffer T}[b = true] =
        Pr{let b ← (do let s ← statesRng (n - k)
                       let bytes ← $ᵗ (List.Vector U8 k)
                       pure (decide (recover k s = bytes.val)))}[b = true] from e _]
    refine prEvent_bind_le_of_forall_le _ _ _ fun s => ?_
    have hm : (do let bytes ← $ᵗ (List.Vector U8 k)
                  pure (decide (recover k s = bytes.val))) =
        (fun bytes : List.Vector U8 k => decide (recover k s = bytes.val)) <$>
          ($ᵗ (List.Vector U8 k)) := by
      rw [map_eq_bind_pure_comp]
      rfl
    rw [hm]
    show prEvent ((fun b => b = true) <$> ((fun bytes : List.Vector U8 k =>
      decide (recover k s = bytes.val)) <$> ($ᵗ (List.Vector U8 k)))) ≤ _
    rw [prEvent_map]
    simp only [decide_eq_true_eq]
    show Pr{let bytes ← $ᵗ (List.Vector U8 k)}[recover k s = bytes.val] ≤ _
    rw [SampleableType.prEvent_uniformSample, card_vector, Fintype.ofEquiv_card,
      Fintype.card_fin]
    have hle : (Finset.univ.filter fun bytes : List.Vector U8 k =>
        recover k s = bytes.val).card ≤ 1 :=
      Finset.card_le_one.2 fun a ha b hb =>
        Subtype.ext ((Finset.mem_filter.1 ha).2.symm.trans (Finset.mem_filter.1 hb).2)
    push_cast
    exact ENNReal.div_le_div_right (by exact_mod_cast hle) _
  have := MeasureTheory.Measure.apply_true_le_add_boolDist
    𝒟[fillReal rngCore statesRng n buffer T] 𝒟[fillIdeal statesRng n buffer T]
  rw [hmass, hmass, hreal] at this
  exact this.trans (add_le_add_left hideal _)

end byte_mask.Entropy.Bridge

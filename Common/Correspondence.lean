import Common.Result
import Common.Byte
import VCVio.EvalDist.EvalDistEq
import VCVio.OracleComp.Constructions.SampleableType.Measure

open Aeneas.Std

namespace BridgingExamples

/-- A deterministic bridge from a functional specification. -/
theorem bridge_of_spec {α : Type} {m : Result α} {value : α} (h : WP.spec m (· = value)) :
    (pure m : ProbComp (Result α)) =ᵈ
    (do let result ← (pure value : ProbComp α)
        pure (Result.ok result)) := by
  obtain ⟨_, hm, rfl⟩ := returns h
  simp [hm]

/-- Continue after a call whose distribution on `entropy` is known. -/
theorem bind_call {R α β : Type} {entropy : ProbComp R} {call : R → Result α}
    {outcome : ProbComp (Result α)}
    (h : (do let state ← entropy; pure (call state)) =ᵈ outcome) (k : α → Result β) :
    (do let state ← entropy
        pure (call state >>= k)) =ᵈ
    (do let result ← outcome
        pure (result >>= k)) := by
  have := h.map (fun result => result >>= k)
  simpa only [map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_def] using this

/-- Apply `g` to the value of a call that succeeds with the distribution of `outcome` on
`entropy`. -/
theorem map_call {R α β : Type} {entropy : ProbComp R} {call : R → Result α}
    {outcome : ProbComp α}
    (h : (do let state ← entropy; pure (call state)) =ᵈ
      (do let value ← outcome; pure (Result.ok value))) (g : α → β) :
    (do let state ← entropy
        pure (g <$> call state)) =ᵈ
    (do let value ← outcome
        pure (Result.ok (g value))) := by
  have := h.map (fun result => g <$> result)
  simp only [map_bind, map_pure, resultMapOk] at this
  exact this

/-- Uniform byte vectors of equal lengths have the same distribution. A buffer's length is
often known only as an equation, such as the length of the slice of a one-byte array. -/
theorem uniformVector_bind_congr {γ : Type} {m k : ℕ} (h : m = k)
    (f : List.Vector U8 m → ProbComp γ) (g : List.Vector U8 k → ProbComp γ)
    (hfg : ∀ v : List.Vector U8 m, f v = g ⟨v.val, h ▸ v.property⟩) :
    (uniformSample (List.Vector U8 m) >>= f) =ᵈ (uniformSample (List.Vector U8 k) >>= g) := by
  subst h
  have : f = g := funext fun v => hfg v
  rw [this]

/-- A uniform byte vector of length `k = 1`, read at index 0, is a uniform byte. -/
theorem uniformVector_one_bind {γ : Type} {k : ℕ} (hk : k = 1) (f : U8 → ProbComp γ) :
    (do
      let bytes ← $ᵗ (List.Vector U8 k)
      f bytes.val[0]!)
    =ᵈ
    (do
      let byte ← $ᵗ U8
      f byte) := by
  subst hk
  have h := (SampleableType.map_uniformSample_evalDistEq_of_bijective
    vectorHead_bijective).bind_left f
  have e : ∀ w : List.Vector U8 1, w.val[0]! = w.head := by
    intro w
    obtain ⟨l, hl⟩ := w
    match l, hl with
    | [x], _ => rfl
  simpa only [bind_map_left, e] using h

end BridgingExamples

import BridgingExamples.LazyOracle.Aeneas
import Common.Result
import Common.Metadata
import Common.Oracle.Buffers

namespace lazy_oracle.Spec

open Aeneas Aeneas.Std BridgingExamples BridgingExamples.Oracle

/-- `fill_bytes` returns a buffer of the same length as the buffer it is given. -/
@[assumption_for rand_core.RngCore.fill_bytes]
def fill_bytes_spec {R : Type} (inst : rand_core.RngCore R) : Prop :=
  ∀ rng buffer rng1 filled,
    inst.fill_bytes rng buffer = .ok (rng1, filled) →
      filled.length = buffer.length

/-- The oracle with no answers. -/
def LazyOracle.new : Result LazyOracle := pure { false_value := none, true_value := none }

/-- `new` returns the same result as `Spec.LazyOracle.new`. -/
@[spec_for lazy_oracle.LazyOracle.new]
theorem new_spec : lazy_oracle.LazyOracle.new = Spec.LazyOracle.new := rfl

/-- Return the answer of the oracle for `key`. On the first query of `key`, the answer is one byte
filled by one `fill_bytes` call, and the oracle stores it. -/
def LazyOracle.query {R : Type} (inst : rand_core.RngCore R) (oracle : LazyOracle) (key : Bool)
    (rng : R) : Result (U8 × LazyOracle × R) :=
  match (if key then oracle.true_value else oracle.false_value) with
  | none => do
    let (rng1, filled) ← inst.fill_bytes rng (zeros 1#usize)
    let value := filled.val[0]!
    let stored := if key then { oracle with true_value := some value }
      else { oracle with false_value := some value }
    pure (value, stored, rng1)
  | some value => pure (value, oracle, rng)

/-- `query` returns the same result as `Spec.LazyOracle.query`. -/
@[spec_for lazy_oracle.LazyOracle.query]
theorem query_spec {R : Type} (inst : rand_core.RngCore R)
    (h : fill_bytes_spec inst)
    (oracle : LazyOracle) (key : Bool) (rng : R) :
    lazy_oracle.LazyOracle.query inst oracle key rng =
    Spec.LazyOracle.query inst oracle key rng := by
  have hfill : ∀ rng1 filled, inst.fill_bytes rng (zeros 1#usize) = .ok (rng1, filled) →
      ∃ byte, filled.val = [byte] := by
    intro rng1 filled hfilled
    have hlen : filled.val.length = 1 := by simpa using h _ _ _ _ hfilled
    exact List.length_eq_one_iff.mp hlen
  cases key
  · cases hc : oracle.false_value <;>
      simp only [lazy_oracle.LazyOracle.query, Spec.LazyOracle.query, hc, Bool.false_eq_true,
        ↓reduceIte, Aeneas.Std.bind_ok, lift, Array.to_slice_mut, uncurry_eq, pure_tc_eq, zeros]
    refine bind_congr_ok _ fun ⟨rng1, filled⟩ hfilled => ?_
    obtain ⟨byte, hbyte⟩ := hfill rng1 filled (by simpa [zeros] using hfilled)
    simp [Array.from_slice, Array.index_usize, hbyte]
  · cases hc : oracle.true_value <;>
      simp only [lazy_oracle.LazyOracle.query, Spec.LazyOracle.query, hc, ↓reduceIte,
        Aeneas.Std.bind_ok, lift, Array.to_slice_mut, uncurry_eq, pure_tc_eq, zeros]
    refine bind_congr_ok _ fun ⟨rng1, filled⟩ hfilled => ?_
    obtain ⟨byte, hbyte⟩ := hfill rng1 filled (by simpa [zeros] using hfilled)
    simp [Array.from_slice, Array.index_usize, hbyte]

end lazy_oracle.Spec

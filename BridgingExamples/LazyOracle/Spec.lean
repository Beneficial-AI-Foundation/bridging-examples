import BridgingExamples.LazyOracle.Aeneas
import Common.Result
import Common.Metadata
import Common.Oracle.Buffers

namespace lazy_oracle.Spec

open Aeneas Aeneas.Std BridgingExamples BridgingExamples.Oracle

/-- The assumed spec of `fill_bytes`: if `fill_bytes(rng, buffer)` returns `(rng1, filled)`, then
`|filled| = |buffer|`. -/
@[assumption_for rand_core.RngCore.fill_bytes]
def fill_bytes_spec {R : Type} (inst : rand_core.RngCore R) : Prop :=
  ∀ rng buffer rng1 filled,
    inst.fill_bytes rng buffer = .ok (rng1, filled) →
      filled.length = buffer.length

/-- `new` returns the oracle with no answers. -/
@[spec_for LazyOracle.new]
theorem new_spec : LazyOracle.new = pure { false_value := none, true_value := none } := rfl

/-- `query` returns the answer of the oracle for `key`. On the first query of `key`, the answer is
one byte that the generator fills from its state `rng`, and the oracle stores it.

Preconditions:
* `h`: `fill_bytes(rng, n)` returns `n` bytes.

Postconditions:

    query(oracle, key, rng) =
      if oracle[key] = ⊥:
        (rng1, value) ← fill_bytes(rng, 1)
        oracle[key] := value
        return (value, oracle, rng1)
      else:
        return (oracle[key], oracle, rng)
-/
@[spec_for LazyOracle.query]
theorem query_spec {R : Type} (inst : rand_core.RngCore R)
    (h : fill_bytes_spec inst)
    (oracle : LazyOracle) (key : Bool) (rng : R) :
    LazyOracle.query inst oracle key rng =
    (match (if key then oracle.true_value else oracle.false_value) with
    | none => do
      let (rng1, filled) ← inst.fill_bytes rng (zeros 1#usize)
      let value := filled.val[0]!
      let stored := if key then { oracle with true_value := some value }
        else { oracle with false_value := some value }
      pure (value, stored, rng1)
    | some value => pure (value, oracle, rng)) := by
  have hfill : ∀ filled, inst.fill_bytes rng (zeros 1#usize) = .ok filled →
      ∃ byte, filled.2.val = [byte] := by
    intro filled hfilled
    have hlen : filled.2.val.length = 1 := by simpa using h _ _ _ _ hfilled
    exact List.length_eq_one_iff.mp hlen
  cases key
  · cases hc : oracle.false_value <;>
      simp only [LazyOracle.query, hc, Bool.false_eq_true, ↓reduceIte, Aeneas.Std.bind_ok, lift,
        Array.to_slice_mut, uncurry_eq, pure_tc_eq, zeros]
    refine bind_congr_ok _ fun filled hfilled => ?_
    obtain ⟨byte, hbyte⟩ := hfill filled (by simpa [zeros] using hfilled)
    simp [Array.from_slice, Array.index_usize, hbyte]
  · cases hc : oracle.true_value <;>
      simp only [LazyOracle.query, hc, ↓reduceIte, Aeneas.Std.bind_ok, lift,
        Array.to_slice_mut, uncurry_eq, pure_tc_eq, zeros]
    refine bind_congr_ok _ fun filled hfilled => ?_
    obtain ⟨byte, hbyte⟩ := hfill filled (by simpa [zeros] using hfilled)
    simp [Array.from_slice, Array.index_usize, hbyte]

end lazy_oracle.Spec

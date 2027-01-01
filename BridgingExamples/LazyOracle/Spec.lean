import BridgingExamples.LazyOracle.Aeneas
import Common.Metadata

namespace lazy_oracle.Spec

open Aeneas Aeneas.Std BridgingExamples

/-- `fill_bytes` succeeds and returns a buffer of the same length as the buffer it is given. -/
@[assumption_for rand_core.RngCore.fill_bytes]
def fill_bytes_spec {R : Type} (inst : rand_core.RngCore R) : Prop :=
  ∀ rng buffer,
    inst.fill_bytes rng buffer ⦃ (_, filled) => filled.length = buffer.length ⦄

/-- `oracle[key]`, the value that the oracle holds for `key`, or `none`. -/
def LazyOracle.entry (oracle : LazyOracle) (key : Bool) : Option U8 :=
  if key then oracle.true_value else oracle.false_value

/-- `new` returns the empty oracle. -/
@[step, spec_for lazy_oracle.LazyOracle.new]
theorem new_spec :
    lazy_oracle.LazyOracle.new
    ⦃ oracle => oracle = { false_value := none, true_value := none } ⦄ := by
  unfold lazy_oracle.LazyOracle.new
  step*

/-- `query(oracle, key)` returns `value` and `oracle[key ↦ value]`, where `value = oracle[key]`
unless this is `none`. -/
@[step, spec_for lazy_oracle.LazyOracle.query]
theorem query_spec {R : Type} (inst : rand_core.RngCore R)
    (h : fill_bytes_spec inst)
    (oracle : LazyOracle) (key : Bool) (rng : R) :
    lazy_oracle.LazyOracle.query inst oracle key rng
    ⦃ (value, oracle1, _) =>
      LazyOracle.entry oracle1 key = some value ∧
      LazyOracle.entry oracle1 (!key) = LazyOracle.entry oracle (!key) ∧
      ∀ stored, LazyOracle.entry oracle key = some stored → value = stored ⦄ := by
  unfold fill_bytes_spec at h
  obtain ⟨no, yes⟩ := oracle
  cases key <;> cases no <;> cases yes <;>
    simp only [lazy_oracle.LazyOracle.query, LazyOracle.entry, Bool.false_eq_true, ite_false,
      ite_true, bind_ok] <;>
    step* <;> simp_all

/-- Two queries in a row for the same key return the same value. -/
@[spec_for lazy_oracle.LazyOracle.query]
theorem query_query {R : Type} (inst : rand_core.RngCore R)
    (h : fill_bytes_spec inst)
    (oracle : LazyOracle) (key : Bool) (rng : R) :
    lazy_oracle.LazyOracle.query inst oracle key rng
    ⦃ (value, oracle1, rng1) =>
      lazy_oracle.LazyOracle.query inst oracle1 key rng1
        ⦃ (value1, _, _) => value1 = value ⦄ ⦄ := by
  step
  step*

end lazy_oracle.Spec

import BridgingExamples.LazyOracle.Aeneas
import Common.Metadata

namespace lazy_oracle.Spec

open Aeneas Aeneas.Std BridgingExamples

/-- `fill_bytes(rng, buffer)` succeeds and returns `(rng1, filled)` with `|filled| = |buffer|`. The
relation `Fill(rng, filled, rng1)` holds for the state, the returned bytes and the new state. -/
@[assumption_for rand_core.RngCore.fill_bytes]
def fill_bytes_spec {R : Type} (inst : rand_core.RngCore R) (Fill : R → List U8 → R → Prop) :
    Prop :=
  ∀ rng buffer,
    inst.fill_bytes rng buffer
    ⦃ (rng1, filled) => filled.length = buffer.length ∧ Fill rng filled rng1 ⦄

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

/-- `query(oracle, key, rng)` returns `(value, oracle[key ↦ value], rng1)`. If `oracle[key]` is not
`none`, then `value = oracle[key]` and `rng1 = rng`. Otherwise, `Fill(rng, [value], rng1)`. -/
@[step, spec_for lazy_oracle.LazyOracle.query]
theorem query_spec {R : Type} (inst : rand_core.RngCore R)
    {Fill} (h : fill_bytes_spec inst Fill)
    (oracle : LazyOracle) (key : Bool) (rng : R) :
    lazy_oracle.LazyOracle.query inst oracle key rng
    ⦃ (value, oracle1, rng1) =>
      LazyOracle.entry oracle1 key = some value ∧
      LazyOracle.entry oracle1 (!key) = LazyOracle.entry oracle (!key) ∧
      match LazyOracle.entry oracle key with
      | some stored => value = stored ∧ rng1 = rng
      | none => Fill rng [value] rng1 ⦄ := by
  unfold fill_bytes_spec at h
  obtain ⟨no, yes⟩ := oracle
  cases key <;> cases no <;> cases yes <;>
    simp only [lazy_oracle.LazyOracle.query, LazyOracle.entry, Bool.false_eq_true, ite_false,
      ite_true, bind_ok] <;>
    step* <;> simp_all
  all_goals
    obtain ⟨_, hs1⟩ := List.length_eq_one_iff.mp (show s1.val.length = 1 by scalar_tac)
    simp_all

/-- Two queries in a row for the same key return the same value. -/
@[spec_for lazy_oracle.LazyOracle.query]
theorem query_query {R : Type} (inst : rand_core.RngCore R)
    {Fill} (h : fill_bytes_spec inst Fill)
    (oracle : LazyOracle) (key : Bool) (rng : R) :
    lazy_oracle.LazyOracle.query inst oracle key rng
    ⦃ (value, oracle1, rng1) =>
      lazy_oracle.LazyOracle.query inst oracle1 key rng1
        ⦃ (value1, _, _) => value1 = value ⦄ ⦄ := by
  step
  step*

end lazy_oracle.Spec

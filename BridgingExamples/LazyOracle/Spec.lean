import BridgingExamples.LazyOracle.Aeneas
import Common.Result
import Common.Metadata
import Common.Oracle.Buffers

namespace lazy_oracle.Spec

open Aeneas Aeneas.Std BridgingExamples BridgingExamples.Oracle

/-- `fill_bytes` succeeds and returns a buffer of the same length as the buffer it is given. -/
@[assumption_for rand_core.RngCore.fill_bytes]
def fill_bytes_spec {R : Type} (inst : rand_core.RngCore R) : Prop :=
  ∀ rng buffer,
    inst.fill_bytes rng buffer ⦃ (_, filled) => filled.length = buffer.length ⦄

/-- The value that the oracle holds for `key`. -/
def LazyOracle.entry (oracle : LazyOracle) (key : Bool) : Option U8 :=
  if key then oracle.true_value else oracle.false_value

/-- `new` returns the empty oracle. -/
@[step, spec_for lazy_oracle.LazyOracle.new]
theorem new_spec :
    lazy_oracle.LazyOracle.new ⦃ oracle =>
      oracle = { false_value := none, true_value := none } ⦄ := by
  unfold lazy_oracle.LazyOracle.new
  step*

/-- The spec program of `new`:

    new() =
      oracle[false] ← none
      oracle[true] ← none
      return oracle
-/
def LazyOracle.new : Result LazyOracle := pure { false_value := none, true_value := none }

/-- `new` returns the same result as `Spec.LazyOracle.new`. -/
@[spec_for lazy_oracle.LazyOracle.new]
theorem new_eq : lazy_oracle.LazyOracle.new = Spec.LazyOracle.new := rfl

/-- `query` returns the value that the oracle holds for `key`, and first stores one if there is
none. -/
@[step, spec_for lazy_oracle.LazyOracle.query]
theorem query_spec {R : Type} (inst : rand_core.RngCore R)
    (h : fill_bytes_spec inst)
    (oracle : LazyOracle) (key : Bool) (rng : R) :
    lazy_oracle.LazyOracle.query inst oracle key rng ⦃ (value, oracle1, _) =>
      LazyOracle.entry oracle1 key = some value ∧
      LazyOracle.entry oracle1 (!key) = LazyOracle.entry oracle (!key) ∧
      ∀ stored, LazyOracle.entry oracle key = some stored → value = stored ⦄ := by
  unfold fill_bytes_spec at h
  obtain ⟨no, yes⟩ := oracle
  cases key <;> cases no <;> cases yes <;>
    simp only [lazy_oracle.LazyOracle.query, LazyOracle.entry, Bool.false_eq_true, ite_false,
      ite_true, bind_ok] <;>
    step* <;> simp_all

/-- The spec program of `query`:

    query(oracle, key, rng) =
      if oracle[key] = some value then
        return (value, oracle, rng)
      (rng1, filled) ← fill_bytes(rng, 1)
      bytes := if |filled| = 1 then filled else [0; 1]
      value := bytes[0]
      return (value, oracle[key ↦ value], rng1)
-/
def LazyOracle.query {R : Type} (inst : rand_core.RngCore R) (oracle : LazyOracle) (key : Bool)
    (rng : R) : Result (U8 × LazyOracle × R) :=
  match (if key then oracle.true_value else oracle.false_value) with
  | none => do
    let (rng1, filled) ← inst.fill_bytes rng (zeros 1#usize)
    let bytes := Array.from_slice (Array.repeat 1#usize 0#u8) filled
    let value := bytes.val[0]!
    let stored := if key then { oracle with true_value := some value }
      else { oracle with false_value := some value }
    pure (value, stored, rng1)
  | some value => pure (value, oracle, rng)

/-- `query` returns the same result as `Spec.LazyOracle.query`. -/
@[spec_for lazy_oracle.LazyOracle.query]
theorem query_eq {R : Type} (inst : rand_core.RngCore R) (oracle : LazyOracle) (key : Bool)
    (rng : R) :
    lazy_oracle.LazyOracle.query inst oracle key rng =
    Spec.LazyOracle.query inst oracle key rng := by
  obtain ⟨no, yes⟩ := oracle
  cases key <;> cases no <;> cases yes <;>
    simp [lazy_oracle.LazyOracle.query, Spec.LazyOracle.query, lift, Array.to_slice_mut,
      uncurry_eq, zeros, pure_tc_eq, Array.index_usize]

/-- Two queries for the same key return the same value. -/
@[spec_for lazy_oracle.LazyOracle.query]
theorem query_query {R : Type} (inst : rand_core.RngCore R)
    (h : fill_bytes_spec inst)
    (oracle : LazyOracle) (key : Bool) (rng : R) :
    (do
      let (value, oracle1, rng1) ← lazy_oracle.LazyOracle.query inst oracle key rng
      let (value1, _, _) ← lazy_oracle.LazyOracle.query inst oracle1 key rng1
      pure (value, value1))
    ⦃ (value, value1) => value1 = value ⦄ := by
  step*

end lazy_oracle.Spec

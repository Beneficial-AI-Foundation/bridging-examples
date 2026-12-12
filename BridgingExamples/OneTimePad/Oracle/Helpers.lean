import BridgingExamples.OneTimePad.Aeneas
import BridgingExamples.OneTimePad.Oracle.Spec
import BridgingExamples.OneTimePad.Oracle.Crypto
import Common.Byte

/-! Definitions and lemmas used by the statements and proofs of `Bridge.lean`. -/

namespace one_time_pad.Oracle.Bridge

open Aeneas Aeneas.Std BridgingExamples one_time_pad.Oracle.Crypto

/-- Fill each buffer with the extracted `fill_bytes`, passing the state that each call returns to
the next call. -/
def fillBytes {R : Type} (inst : rand_core.RngCore R) :
    R → List (Slice U8) → Result (List (Slice U8))
  | _, [] => pure []
  | rng, buffer :: buffers => do
    let (rng1, bytes) ← inst.fill_bytes rng buffer
    let filled ← fillBytes inst rng1 buffers
    pure (bytes :: filled)

/-- Fill each buffer with `Crypto.fill_bytes`. -/
def Crypto.fillBytes : List (Slice U8) → ProbComp (List (Slice U8))
  | [] => pure []
  | buffer :: buffers => do
    let bytes ← Crypto.fill_bytes buffer.length
    let filled ← Crypto.fillBytes buffers
    pure (sliceOfVector buffer bytes :: filled)

theorem xorBlock_eq_xor (a b : Block) : Spec.xorBlock a b = xor a b := rfl

/-- The value of a successful result, and `none` for a failure or divergence. -/
def toOption {α : Type} (r : Result α) : Option α :=
  match r.match with
  | .ok a => some a
  | _ => none

end one_time_pad.Oracle.Bridge

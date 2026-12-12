import BridgingExamples.OneTimePad.Aeneas
import BridgingExamples.OneTimePad.Oracle.Crypto
import Common.Byte

/-! `fillBytes` and `Crypto.fillBytes` fill a list of buffers: the first with the extracted
`fill_bytes`, the second with `Crypto.fill_bytes`. -/

namespace one_time_pad.Oracle.Bridge

open Aeneas Aeneas.Std BridgingExamples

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

end one_time_pad.Oracle.Bridge

import BridgingExamples.ProbSmoke.Aeneas
import Common.Byte
import Common.Metadata

namespace prob_smoke.Oracle.Crypto

open Aeneas.Std BridgingExamples

/-- `length` uniform bytes. -/
@[crypto_for rand_core.RngCore.fill_bytes]
def fill_bytes (length : ℕ) : ProbComp (List.Vector U8 length) :=
  $ᵗ (List.Vector U8 length)

/-- Fill each buffer with `fill_bytes`. -/
def fillBytes : List (Slice U8) → ProbComp (List (Slice U8))
  | [] => pure []
  | buffer :: buffers => do
    let bytes ← fill_bytes buffer.length
    let filled ← fillBytes buffers
    pure (sliceOfVector buffer bytes :: filled)

/-- `length` bytes drawn with `fill_bytes`. -/
def fill_random (length : ℕ) : ProbComp (List.Vector U8 length) :=
  fill_bytes length

end prob_smoke.Oracle.Crypto

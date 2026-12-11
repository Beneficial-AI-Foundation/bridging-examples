import BridgingExamples.ByteMask.Aeneas
import Common.Byte
import Common.Metadata
import VCVio.OracleComp.ProbComp.Basic

namespace byte_mask.Oracle.Crypto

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

/-- Mask `v` with a one-byte pad from `fill_bytes`. Return the pad and the masked byte. -/
def mask (v : U8) : ProbComp (U8 × U8) := do
  let pad ← fill_bytes 1
  pure (pad[0], v ^^^ pad[0])

/-- Remove the pad from a masked byte. -/
def unmask (pad masked : U8) : ProbComp U8 := pure (masked ^^^ pad)

end byte_mask.Oracle.Crypto

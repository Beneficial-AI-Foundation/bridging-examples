import BridgingExamples.MaskPair.Aeneas
import Common.Byte
import Common.Metadata
import VCVio.OracleComp.ProbComp.Basic

namespace mask_pair.Oracle.Crypto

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

-- The crate and the function have the same name, `mask_pair`.
set_option linter.dupNamespace false in
/-- Mask two bytes by two calls of `mask`, each with a fresh pad. The second input is `v2`
combined by XOR with the first masked byte. Return the pad and the masked byte of each call. -/
def mask_pair (v1 v2 : U8) : ProbComp ((U8 × U8) × (U8 × U8)) := do
  let first ← mask v1
  let second ← mask (v2 ^^^ first.2)
  pure (first, second)

end mask_pair.Oracle.Crypto

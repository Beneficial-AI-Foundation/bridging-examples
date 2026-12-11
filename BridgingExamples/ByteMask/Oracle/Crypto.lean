import BridgingExamples.ByteMask.Aeneas
import Common.Byte
import Common.Metadata
import VCVio.OracleComp.ProbComp.Basic

namespace byte_mask.Oracle.Crypto

open Aeneas.Std

/-- `length` uniform bytes. -/
@[crypto_for rand_core.RngCore.fill_bytes]
def fill_bytes (length : ℕ) : ProbComp (List.Vector U8 length) :=
  $ᵗ (List.Vector U8 length)

/-- Mask `v` with a uniform pad. Return the pad and the masked byte. -/
def mask (v : U8) : ProbComp (U8 × U8) := do
  let pad ← $ᵗ U8
  pure (pad, v ^^^ pad)

/-- Remove the pad from a masked byte. -/
def unmask (pad masked : U8) : ProbComp U8 := pure (masked ^^^ pad)

end byte_mask.Oracle.Crypto

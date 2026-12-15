import BridgingExamples.ByteMask.Aeneas
import Common.Byte
import Common.Metadata
import VCVio.OracleComp.ProbComp.Basic

namespace byte_mask.Oracle.Crypto

open Aeneas.Std

/-- The crypto program of `fill_bytes`:

    fill_bytes(length) =
      bytes ←$ ({0,1}^8)^length
      return bytes
-/
@[crypto_for rand_core.RngCore.fill_bytes]
def fill_bytes (length : ℕ) : ProbComp (List.Vector U8 length) :=
  $ᵗ (List.Vector U8 length)

/-- The crypto program of `mask`:

    mask(v) =
      pad ← fill_bytes(1)
      return (pad[0], v ⊕ pad[0])
-/
def mask (v : U8) : ProbComp (U8 × U8) := do
  let pad ← fill_bytes 1
  pure (pad[0], v ^^^ pad[0])

/-- The crypto program of `unmask`:

    unmask(pad, masked) =
      return masked ⊕ pad
-/
def unmask (pad masked : U8) : ProbComp U8 := pure (masked ^^^ pad)

end byte_mask.Oracle.Crypto

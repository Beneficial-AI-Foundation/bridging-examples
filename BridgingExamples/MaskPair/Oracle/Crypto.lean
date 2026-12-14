import BridgingExamples.MaskPair.Aeneas
import Common.Byte
import Common.Metadata
import VCVio.OracleComp.ProbComp.Basic

set_option linter.dupNamespace false

namespace mask_pair.Oracle.Crypto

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

/-- The crypto program of `mask_pair`:

    mask_pair(v1, v2) =
      (pad1, masked1) ← mask(v1)
      (pad2, masked2) ← mask(v2 ⊕ masked1)
      return ((pad1, masked1), (pad2, masked2))
-/
def mask_pair (v1 v2 : U8) : ProbComp ((U8 × U8) × (U8 × U8)) := do
  let (pad1, masked1) ← mask v1
  let (pad2, masked2) ← mask (v2 ^^^ masked1)
  pure ((pad1, masked1), (pad2, masked2))

end mask_pair.Oracle.Crypto

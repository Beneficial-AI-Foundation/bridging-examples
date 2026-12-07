import BridgingExamples.MaskPair.Aeneas
import Common.Byte
import VCVio.OracleComp.ProbComp.Basic

namespace mask_pair.Oracle.Crypto

open Aeneas.Std

/-- Mask `v` with a uniform pad. Return the pad and the masked byte. -/
def mask (v : U8) : ProbComp (U8 × U8) := do
  let pad ← $ᵗ U8
  pure (pad, v ^^^ pad)

-- The crate and the function have the same name, `mask_pair`.
set_option linter.dupNamespace false in
/-- `mask v1` with output `y`, then `mask (v2 ^^^ y.2)` with a fresh pad. Return both outputs. -/
def mask_pair (v1 v2 : U8) : ProbComp ((U8 × U8) × (U8 × U8)) := do
  let y ← mask v1
  let y' ← mask (v2 ^^^ y.2)
  pure (y, y')

end mask_pair.Oracle.Crypto

import BridgingExamples.Smoke.Aeneas
import VCVio.OracleComp.ProbComp.Basic

namespace smoke.Crypto

open Aeneas.Std

/-- The crypto program of `identity_byte`:

    identity_byte(value) =
      return value
-/
def identity_byte (value : U8) : ProbComp U8 := pure value

end smoke.Crypto

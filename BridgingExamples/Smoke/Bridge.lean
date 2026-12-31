import BridgingExamples.Smoke.Spec
import BridgingExamples.Smoke.Crypto
import Common.Correspondence

namespace smoke.Bridge

open Aeneas.Std BridgingExamples

/-- `identity_byte` returns the same byte as `Crypto.identity_byte`. -/
theorem identity_byte_bridge (value : U8) :
    (pure (identity_byte value) : ProbComp _)
    =ᵈ
    (do
      let r ← Crypto.identity_byte value
      pure (Result.ok r)) :=
  bridge_of_spec (Spec.identity_byte_spec value)

end smoke.Bridge

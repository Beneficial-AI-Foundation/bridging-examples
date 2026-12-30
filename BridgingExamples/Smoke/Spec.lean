import BridgingExamples.Smoke.Aeneas
import Common.Metadata

namespace smoke.Spec

open Aeneas Aeneas.Std BridgingExamples

/-- `identity_byte` returns its input. -/
@[step, spec_for identity_byte]
theorem identity_byte_spec (value : U8) : identity_byte value ⦃ r => r = value ⦄ := by
  simp [identity_byte]

end smoke.Spec

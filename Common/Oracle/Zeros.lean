import Aeneas

/-! Buffers for `fill_bytes`: a zero-filled buffer, as `[0u8; n]` in Rust, and the array read back
from a filled buffer. -/

namespace BridgingExamples.Oracle

open Aeneas Aeneas.Std

/-- A zero-filled buffer of length `n`. -/
def zeros (n : Usize) : Slice U8 := (Array.repeat n 0#u8).to_slice

@[simp] theorem zeros_length (n : Usize) : (zeros n).length = n.val := by
  simp [zeros]

/-- The bytes of `buffer` as an array of length `n`, as Rust reads `[0u8; n]` after `fill_bytes`
wrote into it. The array is zero-filled if `buffer` does not hold `n` bytes. -/
def arrayOf (n : Usize) (buffer : Slice U8) : Array U8 n :=
  Array.from_slice (Array.repeat n 0#u8) buffer

end BridgingExamples.Oracle

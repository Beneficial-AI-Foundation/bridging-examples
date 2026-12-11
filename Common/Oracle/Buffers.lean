import Aeneas

/-! Buffers for `fill_bytes`: a zero-filled buffer, as `[0u8; n]` in Rust, the array read back
from a filled buffer, and the number of bytes in a list of buffers. -/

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

/-- Total number of bytes in a list of buffers. -/
def totalBytes (buffers : List (Slice U8)) : ℕ :=
  (buffers.map (fun b => b.length)).sum

@[simp] theorem totalBytes_nil : totalBytes [] = 0 := rfl

@[simp] theorem totalBytes_cons (b : Slice U8) (bs : List (Slice U8)) :
    totalBytes (b :: bs) = b.length + totalBytes bs := by
  simp [totalBytes]

end BridgingExamples.Oracle

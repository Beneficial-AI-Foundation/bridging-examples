import Aeneas

/-! Buffers for `fill_bytes`: a zero-filled buffer, as `[0u8; n]` in Rust, and the number of bytes
in a list of buffers. -/

namespace BridgingExamples.Oracle

open Aeneas Aeneas.Std

/-- A zero-filled buffer of length `n`. -/
def zeros (n : Usize) : Slice U8 := (Array.repeat n 0#u8).to_slice

@[simp] theorem zeros_length (n : Usize) : (zeros n).length = n.val := by
  simp [zeros]

/-- Total number of bytes in a list of buffers. -/
def totalBytes (buffers : List (Slice U8)) : ℕ :=
  (buffers.map (fun b => b.length)).sum

@[simp] theorem totalBytes_nil : totalBytes [] = 0 := rfl

@[simp] theorem totalBytes_cons (b : Slice U8) (bs : List (Slice U8)) :
    totalBytes (b :: bs) = b.length + totalBytes bs := by
  simp [totalBytes]

end BridgingExamples.Oracle

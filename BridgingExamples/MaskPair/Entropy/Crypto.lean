import BridgingExamples.MaskPair.Aeneas
import Common.Byte
import Common.Metadata

namespace mask_pair.Entropy.Crypto

open Aeneas.Std BridgingExamples

/-- Ideal model of `fill_bytes`: it fills `buffer` with uniform bytes and returns the count
`n - buffer.length`, truncated at `0`. The count `n` stands for the bytes that can still be drawn.
The definition draws the bytes for every `n`. The bridges assume `buffer.length ≤ n`. -/
@[crypto_for rand_core.RngCore.fill_bytes]
def fill_bytes (n : ℕ) (buffer : Slice U8) : ProbComp (ℕ × Slice U8) := do
  let bytes ← $ᵗ (List.Vector U8 buffer.length)
  pure (n - buffer.length, sliceOfVector buffer bytes)

/-- Ideal model of `mask`: a uniform pad, `value ^^^ pad`, and the count `n - 1`. -/
def mask (n : ℕ) (value : U8) : ProbComp ((U8 × U8) × ℕ) := do
  let (m, filled) ← fill_bytes n (Array.repeat 1#usize 0#u8).to_slice
  let pad := filled[0]!
  pure ((pad, value ^^^ pad), m)

-- The crate and the function have the same name, `mask_pair`.
set_option linter.dupNamespace false in
/-- Ideal model of `mask_pair`: `mask n v1` with output `(y, m)`, then `mask m (v2 ^^^ y.2)`.
Returns both outputs and the final count. -/
def mask_pair (n : ℕ) (v1 v2 : U8) : ProbComp (((U8 × U8) × (U8 × U8)) × ℕ) := do
  let (masked, m) ← mask n v1
  let (masked', m') ← mask m (v2 ^^^ masked.2)
  pure ((masked, masked'), m')

end mask_pair.Entropy.Crypto

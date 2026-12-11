import Common.Byte
import Common.Result
import VCVio.EvalDist.EvalDistEq
import VCVio.OracleComp.Constructions.SampleableType.Measure

/-!
# Filling a list of buffers

`fillBytes` calls an extracted `fill_bytes` on each buffer of a list, in order, and
`Crypto.fillBytes` does the same with a Crypto `fill_bytes`. Each Oracle bridge assumes that the
two return the same distribution of bytes (`fill_bytes_bridge` in its `Bridge.lean`).
-/

namespace BridgingExamples.Oracle

open Aeneas Aeneas.Std OracleComp

/-- Total number of bytes in a list of buffers. -/
def totalBytes (buffers : List (Slice U8)) : ℕ :=
  (buffers.map (fun b => b.length)).sum

@[simp] theorem totalBytes_nil : totalBytes [] = 0 := rfl

@[simp] theorem totalBytes_cons (b : Slice U8) (bs : List (Slice U8)) :
    totalBytes (b :: bs) = b.length + totalBytes bs := by
  simp [totalBytes]

/-- Fill the buffers in order with `fill`, passing the state from each call to the next. -/
def fillBytes {R : Type} (fill : R → Slice U8 → Result (R × Slice U8)) :
    R → List (Slice U8) → Result (List (Slice U8))
  | _, [] => pure []
  | state, buffer :: buffers => do
    let (state1, bytes) ← fill state buffer
    let filled ← fillBytes fill state1 buffers
    pure (bytes :: filled)

/-- Fill the buffers in order with `fill`, called on the length of each buffer. -/
def Crypto.fillBytes (fill : (length : ℕ) → ProbComp (List.Vector U8 length)) :
    List (Slice U8) → ProbComp (List (Slice U8))
  | [] => pure []
  | buffer :: buffers => do
    let bytes ← fill buffer.length
    let filled ← Crypto.fillBytes fill buffers
    pure (sliceOfVector buffer bytes :: filled)

@[simp] theorem fillBytes_nil {R : Type} (fill : R → Slice U8 → Result (R × Slice U8)) (s : R) :
    fillBytes fill s [] = .ok [] := rfl

/-- Filling `b :: bs` is one call of `fill` on `b`, then filling `bs` from the state returned. -/
theorem fillBytes_cons {R : Type} (fill : R → Slice U8 → Result (R × Slice U8)) (s : R)
    (b : Slice U8) (bs : List (Slice U8)) :
    fillBytes fill s (b :: bs) =
      Aeneas.Std.bind (fill s b) fun p =>
        Aeneas.Std.bind (fillBytes fill p.1 bs) fun xs => .ok (p.2 :: xs) := by
  rw [fillBytes]
  simp only [uncurry_eq, pure_tc_eq]

@[simp] theorem Crypto.fillBytes_nil (fill : (length : ℕ) → ProbComp (List.Vector U8 length)) :
    Crypto.fillBytes fill [] = pure [] := rfl

/-- Filling `b :: bs` is one call of `fill` on the length of `b`, then filling `bs`. -/
theorem Crypto.fillBytes_cons (fill : (length : ℕ) → ProbComp (List.Vector U8 length))
    (b : Slice U8) (bs : List (Slice U8)) :
    Crypto.fillBytes fill (b :: bs) =
      (do
        let bytes ← fill b.length
        let filled ← Crypto.fillBytes fill bs
        pure (sliceOfVector b bytes :: filled)) := rfl

end BridgingExamples.Oracle

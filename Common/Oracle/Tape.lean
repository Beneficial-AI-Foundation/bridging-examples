import Common.Byte
import Common.Result
import Common.Oracle.Buffers
import VCVio.EvalDist.EvalDistEq
import VCVio.OracleComp.Constructions.SampleableType.Measure

/-!
# A generator that satisfies the assumptions of the Oracle bridges

The state of `tapeFill` is a tape of bytes. A call reads the next bytes of the tape. From a uniform
tape of `n` bytes, `tapeFill` fills every list of buffers of at most `n` bytes in total with
uniform bytes (`fillBytes_tape`), and it returns as many bytes as each buffer holds
(`tapeFill_length`). So the assumed spec and bridge of `fill_bytes` hold together for this
generator.

Each bridge defines `fillBytes` and `Crypto.fillBytes` with its own `fill_bytes` built in. Here
they take the function to call, so that the tape generator and uniform bytes can be passed.
-/

namespace BridgingExamples.Oracle

open Aeneas Aeneas.Std OracleComp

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

@[simp] theorem fillBytes_nil {R : Type} (fill : R → Slice U8 → Result (R × Slice U8))
    (s : R) : fillBytes fill s [] = .ok [] := rfl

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

/-- The first `s.length` bytes of `tape`, as a slice. -/
def tapePrefix (s : Slice U8) (tape : List U8) : Slice U8 :=
  Slice.from (tape.take s.length) (le_trans (List.length_take_le _ _) s.property)

/-- The generator whose state is the unread tape. It fills the buffer `s` with the first
`s.length` bytes of the tape and keeps the rest. It fails if the tape is too short. -/
def tapeFill : List U8 → Slice U8 → Result (List U8 × Slice U8) := fun tape s =>
  if s.length ≤ tape.length then Result.ok (tape.drop s.length, tapePrefix s tape)
  else Result.fail .panic

/-- `tapeFill` returns a buffer of the same length as the buffer it is given. -/
theorem tapeFill_length (tape : List U8) (buffer : Slice U8) (tape1 : List U8) (filled : Slice U8)
    (h : tapeFill tape buffer = .ok (tape1, filled)) : filled.length = buffer.length := by
  unfold tapeFill at h
  split at h
  · rename_i hle
    simp only [Result.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨-, rfl⟩ := h
    simp [tapePrefix, hle]
  · simp at h

/-- A uniform tape of `n` bytes. -/
def tapeInitial (n : ℕ) : ProbComp (List U8) := (fun v => v.val) <$> ($ᵗ (List.Vector U8 n))

/-- A uniform vector of length `n` is a uniform prefix of length `m ≤ n` followed by an
independent uniform suffix of length `n - m`. -/
theorem uniformVector_split {γ : Type} :
    ∀ (m n : ℕ), m ≤ n → ∀ g : List U8 → ProbComp γ,
      (do let v ← $ᵗ (List.Vector U8 n); g v.val) =ᵈ
      (do let a ← $ᵗ (List.Vector U8 m)
          let b ← $ᵗ (List.Vector U8 (n - m))
          g (a.val ++ b.val)) := by
  intro m
  induction m with
  | zero =>
    intro n _ g
    have : (fun a : List.Vector U8 0 => (do
        let b ← $ᵗ (List.Vector U8 (n - 0)); g (a.val ++ b.val))) =
        fun _ => (do let v ← $ᵗ (List.Vector U8 n); g v.val) := by
      funext a
      rw [List.Vector.eq_nil a]
      rfl
    rw [this]
    exact (OracleComp.EvalDistEq.bind_const _ _).symm
  | succ m ih =>
    intro n hn g
    obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    rw [Nat.add_sub_add_right]
    refine ((SampleableType.evalDistEq_uniformSample_vector_succ n).bind_left _).trans ?_
    refine EvalDistEq.trans ?_
      ((SampleableType.evalDistEq_uniformSample_vector_succ m).bind_left _).symm
    simp only [bind_assoc, pure_bind]
    refine EvalDistEq.bind_right _ fun x => ?_
    exact ih n (by omega) (fun l => g (x :: l))

/-- On a tape that starts with the bytes `a`, `tapeFill` fills the buffer `b` with `a` and keeps
the rest of the tape. -/
theorem tapeFill_append (b : Slice U8) (a : List.Vector U8 b.length) (rest : List U8) :
    tapeFill (a.val ++ rest) b = .ok (rest, sliceOfVector b a) := by
  have hle : b.length ≤ (a.val ++ rest).length := by simp [a.property]
  have hdrop : (a.val ++ rest).drop b.length = rest := List.drop_left' a.property
  have hprefix : tapePrefix b (a.val ++ rest) = sliceOfVector b a := by
    refine (Slice.eq_iff _ _).mpr ?_
    rw [tapePrefix, Slice.from_val, sliceOfVector_val]
    exact List.take_left' a.property
  simp only [tapeFill, hle, ↓reduceIte, hdrop, hprefix]

/-- From a uniform tape of `n` bytes, `tapeFill` fills a list of buffers of at most `n` bytes in
total with uniform bytes. -/
theorem fillBytes_tapeFill (buffers : List (Slice U8)) :
    ∀ n, totalBytes buffers ≤ n →
      (do
        let tape ← $ᵗ (List.Vector U8 n)
        pure (fillBytes tapeFill tape.val buffers))
      =ᵈ
      (do
        let filled ← Crypto.fillBytes (fun length => $ᵗ (List.Vector U8 length)) buffers
        pure (Result.ok filled)) := by
  induction buffers with
  | nil =>
    intro n _
    simp only [fillBytes_nil, Crypto.fillBytes_nil, pure_bind]
    exact EvalDistEq.bind_const _ _
  | cons b bs ih =>
    intro n hn
    rw [totalBytes_cons] at hn
    refine (uniformVector_split b.length n (by omega)
      (fun tape => pure (fillBytes tapeFill tape (b :: bs)))).trans ?_
    simp only [fillBytes_cons, tapeFill_append, Aeneas.Std.bind_ok, Crypto.fillBytes_cons,
      bind_assoc, pure_bind]
    refine EvalDistEq.bind_right _ fun a => ?_
    have := (ih (n - b.length) (by omega)).map (fun r => (sliceOfVector b a :: ·) <$> r)
    simp only [map_bind, map_pure, resultMapOk] at this
    exact this

/-- A uniform tape of `n` bytes satisfies the assumption of the bridges with the budget `n`: from
`tapeInitial n`, `tapeFill` fills a list of buffers of at most `n` bytes in total with uniform
bytes. -/
theorem fillBytes_tape (n : ℕ) (buffers : List (Slice U8)) (hn : totalBytes buffers ≤ n) :
    (do
      let tape ← tapeInitial n
      pure (fillBytes tapeFill tape buffers))
    =ᵈ
    (do
      let filled ← Crypto.fillBytes (fun length => $ᵗ (List.Vector U8 length)) buffers
      pure (Result.ok filled)) := by
  simpa only [tapeInitial, bind_map_left] using fillBytes_tapeFill buffers n hn

end BridgingExamples.Oracle

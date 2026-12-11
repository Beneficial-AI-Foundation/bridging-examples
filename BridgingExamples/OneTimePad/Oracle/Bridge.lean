import BridgingExamples.OneTimePad.Oracle.Spec
import BridgingExamples.OneTimePad.Oracle.Crypto
import Common.Correspondence
import Common.Metadata
import Common.Oracle.Buffers

/-! Randomness as uniform answers to a fixed list of `fill_bytes` calls. -/

namespace one_time_pad.Oracle.Bridge

open Aeneas Aeneas.Std BridgingExamples BridgingExamples.Oracle one_time_pad.Oracle.Crypto

/-- Fill each buffer with the extracted `fill_bytes`, passing the generator state from each call to
the next. -/
def fillBytes {R : Type} (inst : rand_core.RngCore R) :
    R → List (Slice U8) → Result (List (Slice U8))
  | _, [] => pure []
  | rng, buffer :: buffers => do
    let (rng1, bytes) ← inst.fill_bytes rng buffer
    let filled ← fillBytes inst rng1 buffers
    pure (bytes :: filled)

/-- Fill each buffer with `Crypto.fill_bytes`. -/
def Crypto.fillBytes : List (Slice U8) → ProbComp (List (Slice U8))
  | [] => pure []
  | buffer :: buffers => do
    let bytes ← Crypto.fill_bytes buffer.length
    let filled ← Crypto.fillBytes buffers
    pure (sliceOfVector buffer bytes :: filled)

/-- The assumed bridge of `fill_bytes`: from a generator state drawn from the distribution `seed`,
it fills buffers of at most `n` bytes in total as `Crypto.fill_bytes` does. -/
@[assumption_for rand_core.RngCore.fill_bytes]
def fill_bytes_bridge {R : Type} (inst : rand_core.RngCore R) (seed : ProbComp R)
    (n : ℕ) : Prop :=
  ∀ buffers, totalBytes buffers ≤ n →
    (do
      let rng ← seed
      pure (fillBytes inst rng buffers))
    =ᵈ
    (do
      let filled ← Crypto.fillBytes buffers
      pure (Result.ok filled))

/-- From a state drawn from `seed`, `keygen` returns what `Crypto.otp.keygen` returns. -/
theorem keygen_bridge {R : Type} (inst : rand_core.CryptoRng R) (seed : ProbComp R)
    -- `fill_bytes(rng, n)` returns `n` bytes.
    (hspec : Spec.fill_bytes_spec inst.RngCoreInst)
    -- For `rng ← seed`, the first 16 bytes that `fill_bytes` returns are uniform.
    (hbridge : fill_bytes_bridge inst.RngCoreInst seed 16) :
    (do
      let rng ← seed
      -- The result of `keygen`, without the final generator state.
      pure (Prod.fst <$> keygen inst rng))
    =ᵈ
    (do
      let k ← otp.keygen
      pure (Result.ok k)) := by
  -- A block is determined by its bytes: `ofBytes` gives back a block from its 16 bytes.
  let ofBytes : List U8 → Block := fun bytes =>
    if hb : bytes.length = 16 then Array.from bytes (by simpa using hb)
    else Array.repeat 16#usize 0#u8
  have hofBytes : ∀ key : Block, ofBytes key.val = key := fun key => by simp [ofBytes]
  -- Without the final state, `keygen` is a function of the one buffer that `fillBytes` fills.
  have hfactor : ∀ rng, Prod.fst <$> keygen inst rng =
      (fun filled : List (Slice U8) => ofBytes filled[0]!.val) <$>
        fillBytes inst.RngCoreInst rng [zeros 16#usize] := by
    intro rng
    have hspec := congrArg (fun r => (fun p : List U8 × R => ofBytes p.1) <$> r)
      (Spec.keygen_spec inst hspec rng)
    simp only [resultMap_eq_bind, uncurry_eq, pure_tc_eq, Aeneas.Std.bind_assoc,
      Aeneas.Std.bind_ok, hofBytes] at hspec
    simp only [fillBytes, resultMap_eq_bind, uncurry_eq, pure_tc_eq, Aeneas.Std.bind_assoc,
      Aeneas.Std.bind_ok, List.getElem!_cons_zero]
    exact hspec
  simp only [hfactor]
  -- The assumption replaces the filled buffer by uniform bytes.
  refine (map_call (hbridge [zeros 16#usize] (by simp)) _).trans ?_
  simp only [Crypto.fillBytes, bind_assoc, pure_bind,
    Crypto.fill_bytes, List.getElem!_cons_zero, sliceOfVector_val]
  -- The uniform bytes fill the 16-byte buffer, so they are the bytes of a block.
  refine (uniformVector_bind_congr (by simp : (zeros 16#usize).length = 16) _
    (fun w : List.Vector U8 16 =>
      pure (Result.ok ((arrayEquiv (n := 16#usize)).symm w))) fun w => ?_).trans ?_
  · congr 2
    have hw : w.val.length = 16 := by simp
    rw [Array.eq_iff]
    simp only [ofBytes, hw, ↓reduceDIte, Array.from_val]
    exact (Array.from_val w.val (by simp)).symm
  · simp only [otp, Crypto.fill_bytes, bind_assoc, pure_bind]
    exact EvalDistEq.rfl

theorem xorBlock_eq_xor (a b : Block) : Spec.xorBlock a b = xor a b := rfl

/-- `encrypt(key, message)` returns `key ⊕ message`, as `Crypto.otp.encrypt` does. -/
theorem encrypt_bridge (key message : Block) :
    (pure (encrypt key message) : ProbComp _) =ᵈ
    (do let c ← otp.encrypt key message
        pure (Result.ok c)) :=
  bridge_of_spec (Spec.encrypt_spec key message)

/-- The value of a successful result, and `none` for a failure or divergence. -/
def toOption {α : Type} (r : Result α) : Option α :=
  match r.match with
  | .ok a => some a
  | _ => none

/-- `decrypt(key, c)` returns `key ⊕ c`, as `Crypto.otp.decrypt` does. -/
theorem decrypt_bridge (key c : Block) :
    (pure (toOption (decrypt key c)) : ProbComp _) = otp.decrypt key c := by
  simp [otp, decrypt, Spec.encrypt_eq, xorBlock_eq_xor, toOption]

end one_time_pad.Oracle.Bridge

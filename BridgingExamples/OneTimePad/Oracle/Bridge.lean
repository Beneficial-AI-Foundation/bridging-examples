import BridgingExamples.OneTimePad.Spec
import BridgingExamples.OneTimePad.Oracle.Crypto
import BridgingExamples.OneTimePad.Oracle.Helpers
import Common.Correspondence
import Common.Metadata
import Common.Oracle.Buffers

/-! Randomness as the initial generator state, from which `fill_bytes` returns uniform bytes. -/

namespace one_time_pad.Oracle.Bridge

open Aeneas Aeneas.Std BridgingExamples BridgingExamples.Oracle one_time_pad.Oracle.Crypto

/-- If `totalBytes(buffers) ≤ n`, then for `rng ← initial`, `fillBytes(rng, buffers)` has the
distribution of `Crypto.fillBytes(buffers)`. -/
@[assumption_for rand_core.RngCore.fill_bytes]
def fill_bytes_bridge {R : Type} (inst : rand_core.RngCore R) (initial : ProbComp R)
    (n : ℕ) : Prop :=
  ∀ buffers, totalBytes buffers ≤ n →
    (do
      let rng ← initial
      pure (fillBytes inst rng buffers))
    =ᵈ
    (do
      let filled ← Crypto.fillBytes buffers
      pure (Result.ok filled))

/-- For `rng ← initial`, the key that `keygen(rng)` returns has the distribution of
`Crypto.otp.keygen`. -/
theorem keygen_bridge {R : Type} (inst : rand_core.CryptoRng R) (initial : ProbComp R)
    (hbridge : fill_bytes_bridge inst.RngCoreInst initial 16) :
    (do
      let rng ← initial
      pure (do
        let (key, _) ← keygen inst rng
        pure key))
    =ᵈ
    (do
      let k ← otp.keygen
      pure (Result.ok k)) := by
  -- The pattern keeps the result of `keygen` without the final state.
  show (do let rng ← initial; pure (Prod.fst <$> keygen inst rng)) =ᵈ _
  -- Without the final state, `keygen` is a function of the one buffer that `fillBytes` fills.
  have hfactor : ∀ rng, Prod.fst <$> keygen inst rng =
      (fun filled : List (Slice U8) => Array.from_slice (Array.repeat 16#usize 0#u8) filled[0]!) <$>
        fillBytes inst.RngCoreInst rng [zeros 16#usize] := by
    intro rng
    simp only [keygen, lift, Array.to_slice_mut, zeros, fillBytes, resultMap_eq_bind, uncurry_eq,
      pure_tc_eq, Aeneas.Std.bind_assoc, Aeneas.Std.bind_ok, List.getElem!_cons_zero]
  simp only [hfactor]
  -- The assumption replaces the filled buffer by uniform bytes.
  refine (map_call (hbridge [zeros 16#usize] (by simp)) _).trans ?_
  simp only [Crypto.fillBytes, bind_assoc, pure_bind,
    Crypto.fill_bytes, List.getElem!_cons_zero]
  -- The uniform bytes fill the 16-byte buffer, so they are the bytes of a block.
  refine (uniformVector_bind_congr (by simp : (zeros 16#usize).length = 16) _
    (fun w : List.Vector U8 16 =>
      pure (Result.ok ((arrayEquiv (n := 16#usize)).symm w))) fun w => ?_).trans ?_
  · congr 2
    have hw : w.val.length = 16 := by simp
    rw [Array.eq_iff]
    simp only [Array.from_slice, sliceOfVector_val, hw]
    rfl
  · simp only [otp, Crypto.fill_bytes, bind_assoc, pure_bind]
    exact EvalDistEq.rfl

/-- `encrypt` returns the same ciphertext as `Crypto.otp.encrypt`. -/
theorem encrypt_bridge (key message : Block) :
    (pure (encrypt key message) : ProbComp _) =ᵈ
    (do let c ← otp.encrypt key message
        pure (Result.ok c)) :=
  bridge_of_spec (Spec.encrypt_spec key message)

/-- `decrypt` returns the same message as `Crypto.otp.decrypt`. -/
theorem decrypt_bridge (key c : Block) :
    (pure (toOption (decrypt key c)) : ProbComp _) = otp.decrypt key c := by
  simp [otp, decrypt, Spec.encrypt_eq, xorBlock_eq_xor, toOption]

end one_time_pad.Oracle.Bridge

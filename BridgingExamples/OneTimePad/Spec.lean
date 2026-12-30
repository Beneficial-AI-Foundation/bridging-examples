import BridgingExamples.OneTimePad.Aeneas
import Common.Result
import Common.Metadata
import Common.Oracle.Buffers

namespace one_time_pad.Spec

open Aeneas Aeneas.Std BridgingExamples BridgingExamples.Oracle

/-- `fill_bytes` succeeds and returns a buffer of the same length as the buffer it is given. -/
@[assumption_for rand_core.RngCore.fill_bytes]
def fill_bytes_spec {R : Type} (inst : rand_core.RngCore R) : Prop :=
  ∀ rng buffer,
    inst.fill_bytes rng buffer ⦃ (_, filled) => filled.length = buffer.length ⦄

/-- `keygen` succeeds. -/
@[step, spec_for one_time_pad.keygen]
theorem keygen_spec {R : Type} (inst : rand_core.CryptoRng R)
    (h : fill_bytes_spec inst.RngCoreInst)
    (rng : R) :
    one_time_pad.keygen inst rng ⦃ _ => True ⦄ := by
  unfold fill_bytes_spec at h
  unfold one_time_pad.keygen
  step*

/-- The spec program of `keygen`:

    keygen(rng) =
      (rng1, filled) ← fill_bytes(rng, 16)
      key := if |filled| = 16 then filled else [0; 16]
      return (key, rng1)
-/
def keygen {R : Type} (inst : rand_core.CryptoRng R) (rng : R) :
    Result (Array U8 16#usize × R) := do
  let (rng1, filled) ← inst.RngCoreInst.fill_bytes rng (zeros 16#usize)
  let key := Array.from_slice (Array.repeat 16#usize 0#u8) filled
  pure (key, rng1)

/-- `keygen` returns the same result as `Spec.keygen`. -/
@[spec_for one_time_pad.keygen]
theorem keygen_eq {R : Type} (inst : rand_core.CryptoRng R) (rng : R) :
    one_time_pad.keygen inst rng = Spec.keygen inst rng := by
  simp only [one_time_pad.keygen, Spec.keygen, lift, Array.to_slice_mut, Aeneas.Std.bind_ok,
    uncurry_eq, zeros, pure_tc_eq]

/-- The byte-wise XOR of two blocks. -/
def xorBlock (a b : Array U8 16#usize) : Array U8 16#usize :=
  Array.from (List.zipWith (· ^^^ ·) a.val b.val) (by simp)

theorem xorBlock_val (a b : Array U8 16#usize) :
    (xorBlock a b).val = List.zipWith (· ^^^ ·) a.val b.val := by
  simp only [xorBlock, Array.from_val]

theorem xorBlock_getElem! (a b : Array U8 16#usize) (j : Nat) (hj : j < 16) :
    (xorBlock a b).val[j]! = a.val[j]! ^^^ b.val[j]! := by
  have ha : a.val.length = 16 := by simp
  have hb : b.val.length = 16 := by simp
  simp only [xorBlock_val]
  rw [getElem!_pos _ j (by simp; omega), getElem!_pos _ j (by omega),
    getElem!_pos _ j (by omega), List.getElem_zipWith]

theorem eq_of_getElem! (a b : Array U8 16#usize)
    (h : ∀ j < 16, a.val[j]! = b.val[j]!) : a = b := by
  have ha : a.val.length = 16 := by simp
  have hb : b.val.length = 16 := by simp
  apply Std.Array.ext
  apply List.ext_getElem (by omega)
  intro j hja hjb
  have := h j (by simp at hja; omega)
  rwa [getElem!_pos _ j hja, getElem!_pos _ j hjb] at this

/-- If `i ≤ 16` and the first `i` entries of `c` are the XORs of `key` and `message`, then
`encrypt_loop key message c i` returns `xorBlock key message`. -/
@[spec_for encrypt_loop]
theorem encrypt_loop_spec (key message c : Array U8 16#usize) (i : Usize)
    (hi : i.val ≤ 16)
    (hc : ∀ j < i.val, c.val[j]! = key.val[j]! ^^^ message.val[j]!) :
    encrypt_loop key message c i ⦃ r => r = xorBlock key message ⦄ := by
  unfold encrypt_loop
  apply loop.spec_decr_nat (fun p => 16 - p.2.val)
    (fun p => p.2.val ≤ 16 ∧ ∀ j < p.2.val, p.1.val[j]! = key.val[j]! ^^^ message.val[j]!)
  · rintro ⟨c', i'⟩ ⟨hi', hc'⟩
    simp only [encrypt_loop.body]
    split
    · step*
      simp only at hi' hc'
      refine ⟨by scalar_tac, ?_, by scalar_tac⟩
      intro j hj
      subst a_post
      rw [Array.set_val_eq]
      have hk : key.val.length = 16 := by simp
      have hm : message.val.length = 16 := by simp
      have hc : c'.val.length = 16 := by simp
      rw [getElem!_pos _ j (by simp; scalar_tac)]
      rcases Nat.lt_or_ge j i'.val with h | h
      · rw [List.getElem_set_ne (by omega), ← getElem!_pos]
        exact hc' j h
      · have hj' : j = i'.val := by scalar_tac
        subst hj'
        rw [List.getElem_set_self, getElem!_pos _ _ (by scalar_tac),
          getElem!_pos _ _ (by scalar_tac)]
        apply UScalar.eq_of_val_eq
        simp [i3_post, i1_post, i2_post]
    · simp only at hi' hc'
      simp only [WP.spec_ok]
      apply eq_of_getElem!
      intro j hj
      rw [xorBlock_getElem! _ _ _ hj]
      exact hc' j (by scalar_tac)
  · exact ⟨hi, hc⟩

/-- `encrypt key message` returns `xorBlock key message`. -/
@[step, spec_for encrypt]
theorem encrypt_spec (key message : Array U8 16#usize) :
    encrypt key message ⦃ c => c = xorBlock key message ⦄ := by
  unfold encrypt
  exact encrypt_loop_spec key message _ 0#usize (by simp) (by simp)

theorem encrypt_eq (key message : Array U8 16#usize) :
    encrypt key message = Result.ok (xorBlock key message) := by
  obtain ⟨c, hc, rfl⟩ := returns (encrypt_spec key message)
  exact hc

/-- `decrypt key c` returns `xorBlock key c`. -/
@[step, spec_for decrypt]
theorem decrypt_spec (key c : Array U8 16#usize) : decrypt key c ⦃ m => m = xorBlock key c ⦄ := by
  unfold decrypt
  exact encrypt_spec key c

/-- `decrypt key` returns `message` on `xorBlock key message`. -/
theorem decrypt_encrypt (key message : Array U8 16#usize) :
    decrypt key (xorBlock key message) = Result.ok message := by
  rw [decrypt, encrypt_eq]
  congr 1
  apply eq_of_getElem!
  intro j hj
  rw [xorBlock_getElem! _ _ _ hj, xorBlock_getElem! _ _ _ hj]
  apply UScalar.eq_of_val_eq
  simp

/-- `encrypt key message` succeeds, and `decrypt key` returns `message` on its result. -/
@[spec_for decrypt encrypt]
theorem encrypt_decrypt (key message : Array U8 16#usize) :
    (do let c ← encrypt key message; decrypt key c) = Result.ok message := by
  rw [encrypt_eq, Aeneas.Std.bind_ok, decrypt_encrypt]

end one_time_pad.Spec

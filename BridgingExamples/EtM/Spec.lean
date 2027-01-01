import BridgingExamples.EtM.Aeneas
import Common.Metadata
import Common.Result

namespace etm.Spec

open Aeneas Aeneas.Std BridgingExamples

/-- `fill_bytes` succeeds and returns a buffer of the same length as the buffer it is given. -/
@[assumption_for rand_core.RngCore.fill_bytes]
def fill_bytes_spec {R : Type} (inst : rand_core.RngCore R) : Prop :=
  ∀ rng buffer,
    inst.fill_bytes rng buffer ⦃ (_, filled) => filled.length = buffer.length ⦄

/-- A block of 16 bytes: a message or its encryption. -/
abbrev Block := Array U8 16#usize

/-- The cipher's `decrypt` recovers the message that its `encrypt` encrypted. -/
@[assumption_for Cipher]
def Cipher_spec {E : Type} (cipherInst : Cipher E) (self : E) : Prop :=
  ∀ key nonce message,
    (do
      let body ← cipherInst.encrypt self key nonce message
      cipherInst.decrypt self key nonce body)
    ⦃ decrypted => decrypted = some message ⦄

/-- The authenticator's `verify` accepts the tag that its `authenticate` returns. -/
@[assumption_for Mac]
def Mac_spec {M : Type} (macInst : Mac M) (self : M) : Prop :=
  ∀ key nonce body,
    (do
      let tag ← macInst.authenticate self key nonce body
      macInst.verify self key nonce body tag)
    ⦃ valid => valid = true ⦄

/-- `keygen` succeeds. -/
@[step, spec_for etm.keygen]
theorem keygen_spec {R : Type} (inst : rand_core.RngCore R)
    (h : fill_bytes_spec inst)
    (rng : R) :
    etm.keygen inst rng ⦃ _ => True ⦄ := by
  unfold fill_bytes_spec at h
  unfold etm.keygen
  step*

/-- `encrypt` returns a body that the cipher decrypts to the message, and a tag that the
authenticator accepts. -/
@[step, spec_for etm.encrypt]
theorem encrypt_spec {R E M : Type} (inst : rand_core.RngCore R) (cipherInst : Cipher E)
    (macInst : Mac M) (cipher : E) (mac : M)
    (hcipher : Cipher_spec cipherInst cipher) (hmac : Mac_spec macInst mac)
    (h : fill_bytes_spec inst) (rng : R) (keys : Keys) (message : Block) :
    etm.encrypt inst cipherInst macInst rng cipher mac keys message ⦃ (⟨nonce, body, tag⟩, _) =>
      cipherInst.decrypt cipher keys.enc_key nonce body ⦃ decrypted => decrypted = some message ⦄ ∧
      macInst.verify mac keys.mac_key nonce body tag ⦃ valid => valid = true ⦄ ⦄ := by
  unfold fill_bytes_spec at h
  simp only [Cipher_spec, spec_bind_iff] at hcipher
  simp only [Mac_spec, spec_bind_iff] at hmac
  unfold etm.encrypt
  step*

/-- `decrypt` returns what the cipher decrypts if the tag is accepted, and nothing otherwise. -/
@[step, spec_for etm.decrypt]
theorem decrypt_spec {E M : Type} (cipherInst : Cipher E) (macInst : Mac M) (cipher : E) (mac : M)
    (keys : Keys) (ciphertext : Ciphertext) {accepted : Bool} {message : Option Block}
    (hmac : macInst.verify mac keys.mac_key ciphertext.nonce ciphertext.body ciphertext.tag
      ⦃ valid => valid = accepted ⦄)
    (hcipher : cipherInst.decrypt cipher keys.enc_key ciphertext.nonce ciphertext.body
      ⦃ decrypted => decrypted = message ⦄) :
    etm.decrypt cipherInst macInst cipher mac keys ciphertext ⦃ decrypted =>
      decrypted = if accepted then message else none ⦄ := by
  unfold etm.decrypt
  step*

/-- `decrypt` recovers the message that `encrypt` encrypted. -/
@[spec_for etm.encrypt etm.decrypt]
theorem encrypt_decrypt {R E M : Type} (inst : rand_core.RngCore R) (cipherInst : Cipher E)
    (macInst : Mac M) (cipher : E) (mac : M)
    (hcipher : Cipher_spec cipherInst cipher) (hmac : Mac_spec macInst mac)
    (h : fill_bytes_spec inst) (rng : R) (keys : Keys) (message : Block) :
    (do
      let (ciphertext, _) ← etm.encrypt inst cipherInst macInst rng cipher mac keys message
      etm.decrypt cipherInst macInst cipher mac keys ciphertext)
    ⦃ decrypted => decrypted = some message ⦄ := by
  step
  obtain ⟨hdecrypt, hverify⟩ := ciphertext_post
  step*

end etm.Spec

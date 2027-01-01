import BridgingExamples.EtM.Aeneas
import Common.Metadata

namespace etm.Spec

open Aeneas Aeneas.Std BridgingExamples

/-- `fill_bytes` succeeds and returns a buffer of the same length as the buffer it is given. -/
@[assumption_for rand_core.RngCore.fill_bytes]
def fill_bytes_spec {R : Type} (inst : rand_core.RngCore R) : Prop :=
  ∀ rng buffer,
    inst.fill_bytes rng buffer ⦃ (_, filled) => filled.length = buffer.length ⦄

/-- A block of 16 bytes: a message or its encryption. -/
abbrev Block := Array U8 16#usize

/-- The cipher is correct: `decrypt(key, nonce, encrypt(key, nonce, message)) = some message`. -/
@[assumption_for Cipher]
def Cipher_spec {E : Type} (cipherInst : Cipher E) (self : E) : Prop :=
  ∀ key nonce message,
    cipherInst.encrypt self key nonce message
    ⦃ body =>
      cipherInst.decrypt self key nonce body
        ⦃ decrypted => decrypted = some message ⦄ ⦄

/-- The MAC is correct: `verify(key, nonce, body, authenticate(key, nonce, body)) = true`. -/
@[assumption_for Mac]
def Mac_spec {M : Type} (macInst : Mac M) (self : M) : Prop :=
  ∀ key nonce body,
    macInst.authenticate self key nonce body
    ⦃ tag =>
      macInst.verify self key nonce body tag
        ⦃ valid => valid = true ⦄ ⦄

/-- `keygen` succeeds. -/
@[step, spec_for etm.keygen]
theorem keygen_spec {R : Type} (inst : rand_core.RngCore R)
    (h : fill_bytes_spec inst)
    (rng : R) :
    etm.keygen inst rng ⦃ _ => True ⦄ := by
  unfold fill_bytes_spec at h
  unfold etm.keygen
  step*

/-- `encrypt` returns `(nonce, body, tag)`: `body` decrypts to the message, and `tag` is valid. -/
@[step, spec_for etm.encrypt]
theorem encrypt_spec {R E M : Type} (inst : rand_core.RngCore R) (cipherInst : Cipher E)
    (macInst : Mac M) (cipher : E) (mac : M)
    (hcipher : Cipher_spec cipherInst cipher) (hmac : Mac_spec macInst mac)
    (h : fill_bytes_spec inst) (rng : R) (keys : Keys) (message : Block) :
    etm.encrypt inst cipherInst macInst rng cipher mac keys message
    ⦃ (ciphertext, _) =>
      cipherInst.decrypt cipher keys.enc_key ciphertext.nonce ciphertext.body
        ⦃ decrypted => decrypted = some message ⦄ ∧
      macInst.verify mac keys.mac_key ciphertext.nonce ciphertext.body ciphertext.tag
        ⦃ valid => valid = true ⦄ ⦄ := by
  unfold fill_bytes_spec at h
  unfold Cipher_spec at hcipher
  unfold Mac_spec at hmac
  unfold etm.encrypt
  step*

/-- `decrypt` returns the cipher's decryption of the body if the tag is valid, else `none`. -/
@[step, spec_for etm.decrypt]
theorem decrypt_spec {E M : Type} (cipherInst : Cipher E) (macInst : Mac M) (cipher : E) (mac : M)
    (keys : Keys) (ciphertext : Ciphertext) {accepted : Bool} {message : Option Block}
    (hmac : macInst.verify mac keys.mac_key ciphertext.nonce ciphertext.body ciphertext.tag
      ⦃ valid => valid = accepted ⦄)
    (hcipher : cipherInst.decrypt cipher keys.enc_key ciphertext.nonce ciphertext.body
      ⦃ decrypted => decrypted = message ⦄) :
    etm.decrypt cipherInst macInst cipher mac keys ciphertext
    ⦃ decrypted => decrypted = if accepted then message else none ⦄ := by
  unfold etm.decrypt
  step*

/-- `decrypt(keys, encrypt(keys, message)) = some message`. -/
@[spec_for etm.encrypt etm.decrypt]
theorem encrypt_decrypt {R E M : Type} (inst : rand_core.RngCore R) (cipherInst : Cipher E)
    (macInst : Mac M) (cipher : E) (mac : M)
    (hcipher : Cipher_spec cipherInst cipher) (hmac : Mac_spec macInst mac)
    (h : fill_bytes_spec inst) (rng : R) (keys : Keys) (message : Block) :
    etm.encrypt inst cipherInst macInst rng cipher mac keys message
    ⦃ (ciphertext, _) =>
      etm.decrypt cipherInst macInst cipher mac keys ciphertext
        ⦃ decrypted => decrypted = some message ⦄ ⦄ := by
  step
  step*

end etm.Spec

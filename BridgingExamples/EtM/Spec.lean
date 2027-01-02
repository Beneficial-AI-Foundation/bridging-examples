import BridgingExamples.EtM.Aeneas
import Common.Metadata

namespace etm.Spec

open Aeneas Aeneas.Std BridgingExamples

/-- `fill_bytes(rng, buffer)` succeeds and returns `(rng1, filled)` with `|filled| = |buffer|`. The
relation `Fill(rng, filled, rng1)` holds for the state, the returned bytes and the new state. -/
@[assumption_for rand_core.RngCore.fill_bytes]
def fill_bytes_spec {R : Type} (inst : rand_core.RngCore R) (Fill : R → List U8 → R → Prop) :
    Prop :=
  ∀ rng buffer,
    inst.fill_bytes rng buffer
    ⦃ (rng1, filled) => filled.length = buffer.length ∧ Fill rng filled rng1 ⦄

/-- A key of the cipher or of the MAC. -/
abbrev Key := Array U8 32#usize

/-- A nonce. -/
abbrev Nonce := Array U8 12#usize

/-- A block of 16 bytes: a message, its encryption, or a tag. -/
abbrev Block := Array U8 16#usize

/-- The cipher computes `Enc` and `Dec`, which are correct:
`Dec(key, nonce, Enc(key, nonce, message)) = message`. -/
@[assumption_for Cipher]
def Cipher_spec {E : Type} (cipherInst : Cipher E) (self : E)
    (Enc : Key → Nonce → Block → Block) (Dec : Key → Nonce → Block → Option Block) : Prop :=
  (∀ key nonce message,
    cipherInst.encrypt self key nonce message ⦃ body => body = Enc key nonce message ⦄) ∧
  (∀ key nonce body,
    cipherInst.decrypt self key nonce body ⦃ message => message = Dec key nonce body ⦄) ∧
  (∀ key nonce message, Dec key nonce (Enc key nonce message) = some message)

/-- The MAC computes `Tag` and `Vrfy`, which are correct:
`Vrfy(key, (nonce, body), Tag(key, (nonce, body))) = 1`. -/
@[assumption_for Mac]
def Mac_spec {M : Type} (macInst : Mac M) (self : M)
    (Tag : Key → Nonce → Block → Block) (Vrfy : Key → Nonce → Block → Block → Bool) : Prop :=
  (∀ key nonce body,
    macInst.authenticate self key nonce body ⦃ tag => tag = Tag key nonce body ⦄) ∧
  (∀ key nonce body tag,
    macInst.verify self key nonce body tag ⦃ valid => valid = Vrfy key nonce body tag ⦄) ∧
  (∀ key nonce body, Vrfy key nonce body (Tag key nonce body) = true)

/-- `keygen(rng)` returns `((enc_key, mac_key), rng2)`. For some state `rng1`,
`Fill(rng, enc_key, rng1)` and `Fill(rng1, mac_key, rng2)`. -/
@[step, spec_for etm.keygen]
theorem keygen_spec {R : Type} (inst : rand_core.RngCore R)
    {Fill} (h : fill_bytes_spec inst Fill)
    (rng : R) :
    etm.keygen inst rng
    ⦃ (keys, rng2) => ∃ rng1, Fill rng keys.enc_key rng1 ∧ Fill rng1 keys.mac_key rng2 ⦄ := by
  unfold fill_bytes_spec at h
  unfold etm.keygen
  step*
  exact ⟨rng1, by simp_all, by simp_all⟩

/-- `encrypt` encrypts the message, then authenticates the nonce and the body:

    encrypt((enc_key, mac_key), message; nonce) =
      body ← Enc(enc_key, nonce, message)
      tag ← Tag(mac_key, (nonce, body))
      return (nonce, body, tag)

It also returns the new state `rng1`, with `Fill(rng, nonce, rng1)`. -/
@[step, spec_for etm.encrypt]
theorem encrypt_spec {R E M : Type} (inst : rand_core.RngCore R) (cipherInst : Cipher E)
    (macInst : Mac M) (cipher : E) (mac : M) {Enc Dec Tag Vrfy}
    (hcipher : Cipher_spec cipherInst cipher Enc Dec) (hmac : Mac_spec macInst mac Tag Vrfy)
    {Fill} (h : fill_bytes_spec inst Fill) (rng : R) (keys : Keys) (message : Block) :
    etm.encrypt inst cipherInst macInst rng cipher mac keys message
    ⦃ (ciphertext, rng1) =>
      Fill rng ciphertext.nonce rng1 ∧
      ciphertext.body = Enc keys.enc_key ciphertext.nonce message ∧
      ciphertext.tag = Tag keys.mac_key ciphertext.nonce ciphertext.body ⦄ := by
  unfold fill_bytes_spec at h
  obtain ⟨hencrypt, _, _⟩ := hcipher
  obtain ⟨hauthenticate, _, _⟩ := hmac
  unfold etm.encrypt
  step*
  simp_all

/-- `decrypt` verifies the tag, then decrypts the body:

    decrypt((enc_key, mac_key), (nonce, body, tag)) =
      if Vrfy(mac_key, (nonce, body), tag) = 0 then return ⊥
      return Dec(enc_key, nonce, body)
-/
@[step, spec_for etm.decrypt]
theorem decrypt_spec {E M : Type} (cipherInst : Cipher E) (macInst : Mac M) (cipher : E) (mac : M)
    {Enc Dec Tag Vrfy}
    (hcipher : Cipher_spec cipherInst cipher Enc Dec) (hmac : Mac_spec macInst mac Tag Vrfy)
    (keys : Keys) (ciphertext : Ciphertext) :
    etm.decrypt cipherInst macInst cipher mac keys ciphertext
    ⦃ decrypted =>
      decrypted =
        if Vrfy keys.mac_key ciphertext.nonce ciphertext.body ciphertext.tag
        then Dec keys.enc_key ciphertext.nonce ciphertext.body
        else none ⦄ := by
  obtain ⟨_, hdecrypt, _⟩ := hcipher
  obtain ⟨_, hverify, _⟩ := hmac
  unfold etm.decrypt
  step*

/-- Encrypt then Mac is correct: `decrypt(keys, encrypt(keys, message)) = message`. -/
@[spec_for etm.encrypt etm.decrypt]
theorem encrypt_decrypt {R E M : Type} (inst : rand_core.RngCore R) (cipherInst : Cipher E)
    (macInst : Mac M) (cipher : E) (mac : M) {Enc Dec Tag Vrfy}
    (hcipher : Cipher_spec cipherInst cipher Enc Dec) (hmac : Mac_spec macInst mac Tag Vrfy)
    {Fill} (h : fill_bytes_spec inst Fill) (rng : R) (keys : Keys) (message : Block) :
    etm.encrypt inst cipherInst macInst rng cipher mac keys message
    ⦃ (ciphertext, _) =>
      etm.decrypt cipherInst macInst cipher mac keys ciphertext
        ⦃ decrypted => decrypted = some message ⦄ ⦄ := by
  step
  step*
  simp [*, hcipher.2.2, hmac.2.2]

end etm.Spec

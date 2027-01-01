import BridgingExamples.EtM.Aeneas
import Common.Metadata

namespace etm.Spec

open Aeneas Aeneas.Std BridgingExamples

/-- `fill_bytes` succeeds and returns a buffer of the same length as the buffer it is given. -/
@[assumption_for rand_core.RngCore.fill_bytes]
def fill_bytes_spec {R : Type} (inst : rand_core.RngCore R) : Prop :=
  ∀ rng buffer,
    inst.fill_bytes rng buffer ⦃ (_, filled) => filled.length = buffer.length ⦄

/-- A key of 32 bytes, for the cipher or for the authenticator. -/
abbrev Key := Array U8 32#usize

/-- A block of 16 bytes: a message or its encryption. -/
abbrev Block := Array U8 16#usize

/-- A tag of 16 bytes. -/
abbrev Tag := Array U8 16#usize

/-- A nonce of 12 bytes. -/
abbrev Nonce := Array U8 12#usize

/-- The methods `encrypt` and `decrypt` succeed and return the values of the functions `encryptFn`
and `decryptFn`. -/
@[assumption_for Cipher]
def Cipher_spec {E : Type} (cipherInst : Cipher E) (self : E)
    (encryptFn : Key → Nonce → Block → Block) (decryptFn : Key → Nonce → Block → Option Block) :
    Prop :=
  (∀ key nonce message,
    cipherInst.encrypt self key nonce message ⦃ body => body = encryptFn key nonce message ⦄) ∧
  (∀ key nonce body,
    cipherInst.decrypt self key nonce body ⦃ message => message = decryptFn key nonce body ⦄)

/-- The methods `authenticate` and `verify` succeed and return the values of the functions
`authenticateFn` and `verifyFn`. -/
@[assumption_for Mac]
def Mac_spec {M : Type} (macInst : Mac M) (self : M)
    (authenticateFn : Key → Nonce → Block → Tag) (verifyFn : Key → Nonce → Block → Tag → Bool) :
    Prop :=
  (∀ key nonce body,
    macInst.authenticate self key nonce body ⦃ tag => tag = authenticateFn key nonce body ⦄) ∧
  (∀ key nonce body tag,
    macInst.verify self key nonce body tag ⦃ valid => valid = verifyFn key nonce body tag ⦄)

/-- `keygen` succeeds. -/
@[step, spec_for etm.keygen]
theorem keygen_spec {R : Type} (inst : rand_core.RngCore R)
    (h : fill_bytes_spec inst)
    (rng : R) :
    etm.keygen inst rng ⦃ _ => True ⦄ := by
  unfold fill_bytes_spec at h
  unfold etm.keygen
  step*

/-- `encrypt` returns a nonce, the encryption of the message under this nonce, and the tag of the
two. -/
@[step, spec_for etm.encrypt]
theorem encrypt_spec {R E M : Type} (inst : rand_core.RngCore R) (cipherInst : Cipher E)
    (macInst : Mac M) (cipher : E) (mac : M)
    {encryptFn decryptFn authenticateFn verifyFn}
    (hcipher : Cipher_spec cipherInst cipher encryptFn decryptFn)
    (hmac : Mac_spec macInst mac authenticateFn verifyFn)
    (h : fill_bytes_spec inst) (rng : R) (keys : Keys) (message : Block) :
    etm.encrypt inst cipherInst macInst rng cipher mac keys message ⦃ (ciphertext, _) =>
      ciphertext.body = encryptFn keys.enc_key ciphertext.nonce message ∧
      ciphertext.tag = authenticateFn keys.mac_key ciphertext.nonce ciphertext.body ⦄ := by
  unfold fill_bytes_spec at h
  obtain ⟨hencrypt, _⟩ := hcipher
  obtain ⟨hauthenticate, _⟩ := hmac
  unfold etm.encrypt
  step*

/-- `decrypt` returns the decryption of the body if the tag is accepted, and nothing otherwise. -/
@[step, spec_for etm.decrypt]
theorem decrypt_spec {E M : Type} (cipherInst : Cipher E) (macInst : Mac M) (cipher : E) (mac : M)
    {encryptFn decryptFn authenticateFn verifyFn}
    (hcipher : Cipher_spec cipherInst cipher encryptFn decryptFn)
    (hmac : Mac_spec macInst mac authenticateFn verifyFn)
    (keys : Keys) (ciphertext : Ciphertext) :
    etm.decrypt cipherInst macInst cipher mac keys ciphertext ⦃ message =>
      message = if verifyFn keys.mac_key ciphertext.nonce ciphertext.body ciphertext.tag
        then decryptFn keys.enc_key ciphertext.nonce ciphertext.body else none ⦄ := by
  obtain ⟨_, hdecrypt⟩ := hcipher
  obtain ⟨_, hverify⟩ := hmac
  unfold etm.decrypt
  step*

/-- `decrypt` recovers the message that `encrypt` encrypted, if the cipher decrypts what it encrypts
and the authenticator accepts its own tags. -/
@[spec_for etm.encrypt etm.decrypt]
theorem encrypt_decrypt {R E M : Type} (inst : rand_core.RngCore R) (cipherInst : Cipher E)
    (macInst : Mac M) (cipher : E) (mac : M)
    {encryptFn decryptFn authenticateFn verifyFn}
    (hcipher : Cipher_spec cipherInst cipher encryptFn decryptFn)
    (hmac : Mac_spec macInst mac authenticateFn verifyFn)
    (hinverse : ∀ key nonce message,
      decryptFn key nonce (encryptFn key nonce message) = some message)
    (haccept : ∀ key nonce body, verifyFn key nonce body (authenticateFn key nonce body) = true)
    (h : fill_bytes_spec inst) (rng : R) (keys : Keys) (message : Block) :
    (do
      let (ciphertext, _) ← etm.encrypt inst cipherInst macInst rng cipher mac keys message
      etm.decrypt cipherInst macInst cipher mac keys ciphertext)
    ⦃ decrypted => decrypted = some message ⦄ := by
  step*

end etm.Spec

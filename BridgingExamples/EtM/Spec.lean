import BridgingExamples.EtM.Aeneas
import Common.Result
import Common.Metadata
import Common.Oracle.Buffers

namespace etm.Spec

open Aeneas Aeneas.Std BridgingExamples BridgingExamples.Oracle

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

/-- The cipher implementation computes `encrypt` and `decrypt`. -/
@[assumption_for Cipher]
def Cipher_spec {E : Type} (cipherInst : Cipher E) (self : E)
    (encrypt : Key → Nonce → Block → Block) (decrypt : Key → Nonce → Block → Option Block) : Prop :=
  (∀ key nonce message,
    cipherInst.encrypt self key nonce message ⦃ body => body = encrypt key nonce message ⦄) ∧
  (∀ key nonce body,
    cipherInst.decrypt self key nonce body ⦃ message => message = decrypt key nonce body ⦄)

/-- The authenticator implementation computes `authenticate` and `verify`. -/
@[assumption_for Mac]
def Mac_spec {M : Type} (macInst : Mac M) (self : M)
    (authenticate : Key → Nonce → Block → Tag) (verify : Key → Nonce → Block → Tag → Bool) :
    Prop :=
  (∀ key nonce body,
    macInst.authenticate self key nonce body ⦃ tag => tag = authenticate key nonce body ⦄) ∧
  (∀ key nonce body tag,
    macInst.verify self key nonce body tag ⦃ valid => valid = verify key nonce body tag ⦄)

/-- `keygen` succeeds. -/
@[step, spec_for etm.keygen]
theorem keygen_spec {R : Type} (inst : rand_core.RngCore R)
    (h : fill_bytes_spec inst)
    (rng : R) :
    etm.keygen inst rng ⦃ _ => True ⦄ := by
  unfold fill_bytes_spec at h
  unfold etm.keygen
  step*

/-- The spec program of `keygen`:

    keygen(rng) =
      (rng1, b1) ← fill_bytes(rng, 32)
      (rng2, b2) ← fill_bytes(rng1, 32)
      enc_key := if |b1| = 32 then b1 else [0; 32]
      mac_key := if |b2| = 32 then b2 else [0; 32]
      return ((enc_key, mac_key), rng2)
-/
def keygen {R : Type} (inst : rand_core.RngCore R) (rng : R) : Result (Keys × R) := do
  let (rng1, b1) ← inst.fill_bytes rng (zeros 32#usize)
  let (rng2, b2) ← inst.fill_bytes rng1 (zeros 32#usize)
  let enc_key := Array.from_slice (Array.repeat 32#usize 0#u8) b1
  let mac_key := Array.from_slice (Array.repeat 32#usize 0#u8) b2
  pure ({ enc_key, mac_key }, rng2)

/-- `keygen` returns the same result as `Spec.keygen`. -/
@[spec_for etm.keygen]
theorem keygen_eq {R : Type} (inst : rand_core.RngCore R) (rng : R) :
    etm.keygen inst rng = Spec.keygen inst rng := by
  simp only [etm.keygen, Spec.keygen, lift, Array.to_slice_mut, Aeneas.Std.bind_ok, uncurry_eq,
    zeros, pure_tc_eq]

/-- `encrypt` returns a nonce, the encryption of the message under this nonce, and the tag of the
two. -/
@[step, spec_for etm.encrypt]
theorem encrypt_spec {R E M : Type} (inst : rand_core.RngCore R) (cipherInst : Cipher E)
    (macInst : Mac M) (cipher : E) (mac : M)
    {encryptBlock decryptBlock authenticate verify}
    (hcipher : Cipher_spec cipherInst cipher encryptBlock decryptBlock)
    (hmac : Mac_spec macInst mac authenticate verify)
    (h : fill_bytes_spec inst) (rng : R) (keys : Keys) (message : Block) :
    etm.encrypt inst cipherInst macInst rng cipher mac keys message ⦃ (ciphertext, _) =>
      ciphertext.body = encryptBlock keys.enc_key ciphertext.nonce message ∧
      ciphertext.tag = authenticate keys.mac_key ciphertext.nonce ciphertext.body ⦄ := by
  unfold fill_bytes_spec at h
  obtain ⟨hencrypt, _⟩ := hcipher
  obtain ⟨hauthenticate, _⟩ := hmac
  unfold etm.encrypt
  step*

/-- The spec program of `encrypt`:

    encrypt(rng, cipher, mac, (enc_key, mac_key), message) =
      (rng1, filled) ← fill_bytes(rng, 12)
      nonce := if |filled| = 12 then filled else [0; 12]
      body ← cipher.encrypt(enc_key, nonce, message)
      tag ← mac.authenticate(mac_key, nonce, body)
      return ((nonce, body, tag), rng1)
-/
def encrypt {R E M : Type} (inst : rand_core.RngCore R) (cipherInst : Cipher E) (macInst : Mac M)
    (rng : R) (cipher : E) (mac : M) (keys : Keys) (message : Array U8 16#usize) :
    Result (Ciphertext × R) := do
  let (rng1, filled) ← inst.fill_bytes rng (zeros 12#usize)
  let nonce := Array.from_slice (Array.repeat 12#usize 0#u8) filled
  let body ← cipherInst.encrypt cipher keys.enc_key nonce message
  let tag ← macInst.authenticate mac keys.mac_key nonce body
  pure ({ nonce, body, tag }, rng1)

/-- `encrypt` returns the same result as `Spec.encrypt`. -/
@[spec_for etm.encrypt]
theorem encrypt_eq {R E M : Type} (inst : rand_core.RngCore R) (cipherInst : Cipher E)
    (macInst : Mac M) (rng : R) (cipher : E) (mac : M) (keys : Keys)
    (message : Array U8 16#usize) :
    etm.encrypt inst cipherInst macInst rng cipher mac keys message =
    Spec.encrypt inst cipherInst macInst rng cipher mac keys message := by
  simp only [etm.encrypt, Spec.encrypt, lift, Array.to_slice_mut, Aeneas.Std.bind_ok, uncurry_eq,
    zeros, pure_tc_eq]

/-- `decrypt` returns the decryption of the body if the tag is accepted, and nothing otherwise. -/
@[step, spec_for etm.decrypt]
theorem decrypt_spec {E M : Type} (cipherInst : Cipher E) (macInst : Mac M) (cipher : E) (mac : M)
    {encryptBlock decryptBlock authenticate verify}
    (hcipher : Cipher_spec cipherInst cipher encryptBlock decryptBlock)
    (hmac : Mac_spec macInst mac authenticate verify)
    (keys : Keys) (ciphertext : Ciphertext) :
    etm.decrypt cipherInst macInst cipher mac keys ciphertext ⦃ message =>
      message = if verify keys.mac_key ciphertext.nonce ciphertext.body ciphertext.tag
        then decryptBlock keys.enc_key ciphertext.nonce ciphertext.body else none ⦄ := by
  obtain ⟨_, hdecrypt⟩ := hcipher
  obtain ⟨_, hverify⟩ := hmac
  unfold etm.decrypt
  step*

/-- The spec program of `decrypt`:

    decrypt(cipher, mac, (enc_key, mac_key), (nonce, body, tag)) =
      valid ← mac.verify(mac_key, nonce, body, tag)
      if valid then return cipher.decrypt(enc_key, nonce, body)
      else return none
-/
def decrypt {E M : Type} (cipherInst : Cipher E) (macInst : Mac M) (cipher : E) (mac : M)
    (keys : Keys) (ciphertext : Ciphertext) : Result (Option (Array U8 16#usize)) := do
  let valid ← macInst.verify mac keys.mac_key ciphertext.nonce ciphertext.body ciphertext.tag
  if valid then cipherInst.decrypt cipher keys.enc_key ciphertext.nonce ciphertext.body
  else pure none

/-- `decrypt` returns the same result as `Spec.decrypt`. -/
@[spec_for etm.decrypt]
theorem decrypt_eq {E M : Type} (cipherInst : Cipher E) (macInst : Mac M) (cipher : E)
    (mac : M) (keys : Keys) (ciphertext : Ciphertext) :
    etm.decrypt cipherInst macInst cipher mac keys ciphertext =
    Spec.decrypt cipherInst macInst cipher mac keys ciphertext := rfl

/-- `decrypt` recovers the message that `encrypt` encrypted, if the cipher decrypts what it encrypts
and the authenticator accepts its own tags. -/
@[spec_for etm.encrypt etm.decrypt]
theorem encrypt_decrypt {R E M : Type} (inst : rand_core.RngCore R) (cipherInst : Cipher E)
    (macInst : Mac M) (cipher : E) (mac : M)
    {encryptBlock decryptBlock authenticate verify}
    (hcipher : Cipher_spec cipherInst cipher encryptBlock decryptBlock)
    (hmac : Mac_spec macInst mac authenticate verify)
    (hinverse : ∀ key nonce message,
      decryptBlock key nonce (encryptBlock key nonce message) = some message)
    (haccept : ∀ key nonce body, verify key nonce body (authenticate key nonce body) = true)
    (h : fill_bytes_spec inst) (rng : R) (keys : Keys) (message : Block) :
    (do
      let (ciphertext, _) ← etm.encrypt inst cipherInst macInst rng cipher mac keys message
      etm.decrypt cipherInst macInst cipher mac keys ciphertext)
    ⦃ decrypted => decrypted = some message ⦄ := by
  step*

end etm.Spec

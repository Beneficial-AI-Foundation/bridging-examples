import BridgingExamples.Commitment.Aeneas
import Common.Result
import Common.Metadata
import Common.Oracle.Buffers

namespace commitment.Spec

open Aeneas Aeneas.Std BridgingExamples BridgingExamples.Oracle

/-- `fill_bytes` succeeds and returns a buffer of the same length as the buffer it is given. -/
@[assumption_for rand_core.RngCore.fill_bytes]
def fill_bytes_spec {R : Type} (inst : rand_core.RngCore R) : Prop :=
  ∀ rng buffer,
    inst.fill_bytes rng buffer ⦃ (_, filled) => filled.length = buffer.length ⦄

/-- The hash implementation computes `hash`. -/
@[assumption_for ByteHash]
def ByteHash_spec {H : Type} (hashInst : ByteHash H) (self : H) (hash : U8 → U8 → U8) : Prop :=
  ∀ message salt,
    hashInst.hash self message salt ⦃ c => c = hash message salt ⦄

/-- `commit` returns the hash of the message with a salt, and the message and the salt as the
opening. -/
@[step, spec_for commitment.commit]
theorem commit_spec {H R : Type} (hashInst : ByteHash H) (inst : rand_core.RngCore R)
    (self : H) {hash : U8 → U8 → U8} (hhash : ByteHash_spec hashInst self hash)
    (h : fill_bytes_spec inst) (rng : R) (message : U8) :
    commitment.commit hashInst inst self rng message ⦃ ((c, opening), _) =>
      opening.message = message ∧ c = hash message opening.salt ⦄ := by
  unfold fill_bytes_spec at h
  unfold ByteHash_spec at hhash
  unfold commitment.commit
  step*

/-- The spec program of `commit`:

    commit(hash, rng, message) =
      (rng1, filled) ← fill_bytes(rng, 1)
      salt := if |filled| = 1 then filled else [0; 1]
      c ← hash(message, salt[0])
      return ((c, (message, salt[0])), rng1)
-/
def commit {H R : Type} (hashInst : ByteHash H) (inst : rand_core.RngCore R) (hash : H) (rng : R)
    (message : U8) : Result ((U8 × Opening) × R) := do
  let (rng1, filled) ← inst.fill_bytes rng (zeros 1#usize)
  let salt := Array.from_slice (Array.repeat 1#usize 0#u8) filled
  let c ← hashInst.hash hash message salt.val[0]!
  pure ((c, { message, salt := salt.val[0]! }), rng1)

/-- `commit` returns the same result as `Spec.commit`. -/
@[spec_for commitment.commit]
theorem commit_eq {H R : Type} (hashInst : ByteHash H) (inst : rand_core.RngCore R)
    (hash : H) (rng : R) (message : U8) :
    commitment.commit hashInst inst hash rng message =
    Spec.commit hashInst inst hash rng message := by
  simp [commitment.commit, Spec.commit, lift, Array.to_slice_mut, uncurry_eq, zeros, pure_tc_eq,
    Array.index_usize]

/-- `verify` returns whether the commitment is the hash of the opening. -/
@[step, spec_for commitment.verify]
theorem verify_spec {H : Type} (hashInst : ByteHash H) (self : H) {hash : U8 → U8 → U8}
    (hhash : ByteHash_spec hashInst self hash) (c : U8) (opening : Opening) :
    commitment.verify hashInst self c opening ⦃ valid =>
      valid = decide (c = hash opening.message opening.salt) ⦄ := by
  unfold ByteHash_spec at hhash
  unfold commitment.verify
  step*

/-- The spec program of `verify`:

    verify(hash, c, (message, salt)) =
      hashed ← hash(message, salt)
      return (c = hashed)
-/
def verify {H : Type} (hashInst : ByteHash H) (hash : H) (c : U8) (opening : Opening) :
    Result Bool := do
  let hashed ← hashInst.hash hash opening.message opening.salt
  pure (c = hashed)

/-- `verify` returns the same result as `Spec.verify`. -/
@[spec_for commitment.verify]
theorem verify_eq {H : Type} (hashInst : ByteHash H) (hash : H) (c : U8) (opening : Opening) :
    commitment.verify hashInst hash c opening = Spec.verify hashInst hash c opening := rfl

/-- `verify` accepts the commitment and the opening that `commit` returns. -/
@[spec_for commitment.commit commitment.verify]
theorem commit_verify {H R : Type} (hashInst : ByteHash H) (inst : rand_core.RngCore R)
    (self : H) {hash : U8 → U8 → U8} (hhash : ByteHash_spec hashInst self hash)
    (h : fill_bytes_spec inst) (rng : R) (message : U8) :
    (do
      let ((c, opening), _) ← commitment.commit hashInst inst self rng message
      commitment.verify hashInst self c opening)
    ⦃ valid => valid = true ⦄ := by
  step*
  simp_all

end commitment.Spec

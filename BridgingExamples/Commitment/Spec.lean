import BridgingExamples.Commitment.Aeneas
import Common.Result
import Common.Metadata
import Common.Oracle.Buffers

namespace commitment.Spec

open Aeneas Aeneas.Std BridgingExamples BridgingExamples.Oracle

/-- If `fill_bytes` succeeds, the buffer it returns has the same length as the buffer it is
given. -/
@[assumption_for rand_core.RngCore.fill_bytes]
def fill_bytes_spec {R : Type} (inst : rand_core.RngCore R) : Prop :=
  ∀ rng buffer rng1 filled,
    inst.fill_bytes rng buffer = .ok (rng1, filled) →
      filled.length = buffer.length

/-- The spec program of `commit`:

    commit(hash, rng, message) =
      (rng1, salt) ← fill_bytes(rng, 1)
      c ← hash(message, salt[0])
      return ((c, (message, salt[0])), rng1)
-/
def commit {H R : Type} (hashInst : ByteHash H) (inst : rand_core.RngCore R) (hash : H) (rng : R)
    (message : U8) : Result ((U8 × Opening) × R) := do
  let (rng1, salt) ← inst.fill_bytes rng (zeros 1#usize)
  let c ← hashInst.hash hash message salt.val[0]!
  pure ((c, { message, salt := salt.val[0]! }), rng1)

/-- `commit` returns the same result as `Spec.commit`. -/
@[spec_for commitment.commit]
theorem commit_spec {H R : Type} (hashInst : ByteHash H) (inst : rand_core.RngCore R)
    (h : fill_bytes_spec inst)
    (hash : H) (rng : R) (message : U8) :
    commitment.commit hashInst inst hash rng message =
    Spec.commit hashInst inst hash rng message := by
  simp only [commitment.commit, Spec.commit, lift, Array.to_slice_mut, Aeneas.Std.bind_ok,
    uncurry_eq, zeros, pure_tc_eq]
  refine bind_congr_ok _ fun ⟨rng1, filled⟩ hfill => ?_
  have hlen : filled.val.length = 1 := by simpa using h _ _ _ _ hfill
  obtain ⟨byte, hbyte⟩ := List.length_eq_one_iff.mp hlen
  simp [Array.from_slice, Array.index_usize, hbyte]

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
theorem verify_spec {H : Type} (hashInst : ByteHash H) (hash : H) (c : U8) (opening : Opening) :
    commitment.verify hashInst hash c opening = Spec.verify hashInst hash c opening := rfl

end commitment.Spec

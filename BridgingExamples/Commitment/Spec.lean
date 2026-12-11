import BridgingExamples.Commitment.Aeneas
import Common.Result
import Common.Metadata
import Common.Oracle.Buffers

namespace commitment.Spec

open Aeneas Aeneas.Std BridgingExamples BridgingExamples.Oracle

/-- The assumed spec of `fill_bytes`: if `fill_bytes(rng, buffer)` returns `(rng1, filled)`, then
`|filled| = |buffer|`. -/
@[assumption_for rand_core.RngCore.fill_bytes]
def fill_bytes_spec {R : Type} (inst : rand_core.RngCore R) : Prop :=
  ∀ rng buffer rng1 filled,
    inst.fill_bytes rng buffer = .ok (rng1, filled) →
      filled.length = buffer.length

/-- `commit` hashes `message` with a one-byte salt that the generator fills from its state `rng`.

Preconditions:
* `h`: `fill_bytes(rng, n)` returns `n` bytes.

Postconditions:

    commit(hash, rng, message) =
      (rng1, salt) ← fill_bytes(rng, 1)
      c ← hash(message, salt)
      return ((c, (message, salt)), rng1)
-/
@[spec_for commit]
theorem commit_spec {H R : Type} (hashInst : ByteHash H) (inst : rand_core.RngCore R)
    (h : fill_bytes_spec inst)
    (hash : H) (rng : R) (message : U8) :
    commit hashInst inst hash rng message =
    (do
      let (rng1, salt) ← inst.fill_bytes rng (zeros 1#usize)
      let c ← hashInst.hash hash message salt.val[0]!
      pure ((c, { message, salt := salt.val[0]! }), rng1)) := by
  simp only [commit, lift, Array.to_slice_mut, Aeneas.Std.bind_ok, uncurry_eq, zeros, pure_tc_eq]
  refine bind_congr_ok _ fun filled hfill => ?_
  have hlen : filled.2.val.length = 1 := by simpa using h _ _ _ _ hfill
  obtain ⟨byte, hbyte⟩ := List.length_eq_one_iff.mp hlen
  simp [Array.from_slice, Array.index_usize, hbyte]

/-- `verify` hashes the opening and compares the result with `commitment`.

Postconditions:

    verify(hash, commitment, (message, salt)) =
      c ← hash(message, salt)
      return (commitment = c)
-/
@[spec_for verify]
theorem verify_spec {H : Type} (hashInst : ByteHash H) (hash : H) (commitment : U8)
    (opening : Opening) :
    verify hashInst hash commitment opening =
    (do
      let c ← hashInst.hash hash opening.message opening.salt
      pure (commitment = c)) := rfl

end commitment.Spec

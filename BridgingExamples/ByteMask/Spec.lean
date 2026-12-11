import BridgingExamples.ByteMask.Aeneas
import Common.Result
import Common.Metadata
import Common.Oracle.Buffers

namespace byte_mask.Spec

open Aeneas Aeneas.Std BridgingExamples BridgingExamples.Oracle

/-- The assumed spec of `fill_bytes`: if `fill_bytes(rng, buffer)` returns `(rng1, filled)`, then
`|filled| = |buffer|`. -/
@[assumption_for rand_core.RngCore.fill_bytes]
def fill_bytes_spec {R : Type} (inst : rand_core.RngCore R) : Prop :=
  ∀ rng buffer rng1 filled,
    inst.fill_bytes rng buffer = .ok (rng1, filled) →
      filled.length = buffer.length

/-- `mask` masks the byte `v` with a one-byte pad that the generator fills from its state `rng`.

Preconditions:
* `h`: `fill_bytes(rng, n)` returns `n` bytes.

Postconditions:

    mask(rng, v) =
      (rng1, pad) ← fill_bytes(rng, 1)
      return ((pad, v ⊕ pad), rng1)
-/
@[spec_for mask]
theorem mask_spec {R : Type} (inst : rand_core.RngCore R)
    (h : fill_bytes_spec inst)
    (rng : R) (v : U8) :
    mask inst rng v =
    (do
      let (rng1, pad) ← inst.fill_bytes rng (zeros 1#usize)
      pure ((pad.val[0]!, v ^^^ pad.val[0]!), rng1)) := by
  simp only [mask, lift, Array.to_slice_mut, Aeneas.Std.bind_ok, uncurry_eq, zeros, pure_tc_eq]
  refine bind_congr_ok _ fun filled hfill => ?_
  have hlen : filled.2.val.length = 1 := by simpa using h _ _ _ _ hfill
  obtain ⟨byte, hbyte⟩ := List.length_eq_one_iff.mp hlen
  simp [Array.from_slice, Array.index_usize, hbyte]

/-- `unmask pad masked` returns `masked ^^^ pad`. -/
@[step]
theorem unmask_spec (pad masked : U8) : unmask pad masked ⦃ r => r = masked ^^^ pad ⦄ := by
  simp [unmask]

/-- Unmasking with the pad gives back the value. -/
@[spec_for unmask]
theorem unmask_mask (pad v : U8) : unmask pad (v ^^^ pad) = Result.ok v := by
  simp only [unmask]
  congr 1
  apply UScalar.eq_of_val_eq
  simp

end byte_mask.Spec

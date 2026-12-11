import BridgingExamples.MaskPair.Aeneas
import Common.Result
import Common.Metadata
import Common.Oracle.Buffers

namespace mask_pair.Spec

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

/-- `mask_pair` masks `v1`, then `v2` XOR the first masked byte `c1`, each with a one-byte pad that
the generator fills, from its state `rng`.

Preconditions:
* `h`: `fill_bytes(rng, n)` returns `n` bytes.

Postconditions:

    mask_pair(rng, v1, v2) =
      (rng1, pad1) ← fill_bytes(rng, 1)
      c1 := v1 ⊕ pad1
      (rng2, pad2) ← fill_bytes(rng1, 1)
      return (((pad1, c1), (pad2, (v2 ⊕ c1) ⊕ pad2)), rng2)
-/
@[spec_for mask_pair]
theorem mask_pair_spec {R : Type} (inst : rand_core.RngCore R)
    (h : fill_bytes_spec inst)
    (rng : R) (v1 v2 : U8) :
    mask_pair inst rng v1 v2 =
    (do
      let (rng1, b1) ← inst.fill_bytes rng (zeros 1#usize)
      let pad1 := b1.val[0]!
      let c1 := v1 ^^^ pad1
      let (rng2, b2) ← inst.fill_bytes rng1 (zeros 1#usize)
      let pad2 := b2.val[0]!
      pure (((pad1, c1), (pad2, (v2 ^^^ c1) ^^^ pad2)), rng2)) := by
  simp only [mask_pair, mask_spec inst h, lift, Aeneas.Std.bind_ok, uncurry_eq, pure_tc_eq,
    Aeneas.Std.bind_assoc]

end mask_pair.Spec

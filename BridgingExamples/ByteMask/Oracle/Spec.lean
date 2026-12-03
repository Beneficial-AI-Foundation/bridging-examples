import BridgingExamples.ByteMask.Aeneas
import Common.Result
import Common.Metadata

namespace byte_mask.Oracle.Spec

open Aeneas Aeneas.Std BridgingExamples

/-- The one-byte buffer that `mask` passes to `fill_bytes`. -/
def padBuf : Slice U8 := (Array.repeat 1#usize 0#u8).to_slice

theorem padBuf_length : padBuf.length = 1 := by
  simp only [padBuf, Slice.length, Array.val_to_slice, Aeneas.Std.Array.length_eq]; rfl

/-- If `fill_bytes` fills `padBuf` with the one byte `x` and returns the state `rng1`, then
`mask` returns the pad `x`, the masked byte `v ^^^ x` and the state `rng1`. -/
@[spec_for mask]
theorem mask_spec {R : Type} (inst : rand_core.RngCore R) (rng rng1 : R) (v x : U8)
    (b : Slice U8) (hfill : inst.fill_bytes rng padBuf = Result.ok (rng1, b))
    (hb : b.val = [x]) :
    mask inst rng v = Result.ok ((x, v ^^^ x), rng1) := by
  simp only [padBuf] at hfill
  simp only [mask, lift, Array.to_slice_mut, Aeneas.Std.bind_ok, uncurry_eq, hfill]
  simp [Array.from_slice, Array.index_usize, hb]

/-- The pad that `mask` reads from the answer `b` of `fill_bytes`. If `b` does not have one byte,
`Array.from_slice` keeps the zero buffer, so the pad is `0`. -/
def padOf (b : Slice U8) : U8 :=
  if b.val.length = 1 then b.val[0]! else 0#u8

/-- What `mask` returns on `v` when `fill_bytes` answers `b`: the pad and the masked byte. -/
def maskOut (v : U8) (b : Slice U8) : U8 × U8 := (padOf b, v ^^^ padOf b)

/-- For every generator `inst`, `mask inst rng v` calls `fill_bytes` once on `padBuf`, and returns
`maskOut v` of its answer and the state that `fill_bytes` returns. Failures and divergence of
`fill_bytes` pass through. The proof is the demonic spec of the rest of `mask`: for every answer
of `fill_bytes`, the rest returns `maskOut v` of it (`bind_eq_map_of_spec`, then `step`). -/
@[spec_for mask]
theorem mask_eq_map {R : Type} (inst : rand_core.RngCore R) (rng : R) (v : U8) :
    mask inst rng v = (fun p => (maskOut v p.2, p.1)) <$> inst.fill_bytes rng padBuf := by
  simp only [mask, lift, Array.to_slice_mut, Aeneas.Std.bind_ok, uncurry_eq]
  refine bind_eq_map_of_spec _ fun p => ?_
  step*
  by_cases h : p.2.val.length = 1 <;> simp [i_post, maskOut, padOf, Array.from_slice, h]

/-- `mask_pair` is two calls of `mask` on one generator: the second call starts from the state that
the first returns, and its input is `v2 ^^^ y.2`, where `y.2` is the masked byte of the first call.
This is the composite of `Bridge.mask_twice_bridge`, with `v' := fun y => v2 ^^^ y.2`. -/
@[spec_for mask_pair]
theorem mask_pair_eq {R : Type} (inst : rand_core.RngCore R) (rng : R) (v1 v2 : U8) :
    mask_pair inst rng v1 v2 =
      Aeneas.Std.bind (mask inst rng v1) fun q =>
        Aeneas.Std.bind (mask inst q.2 (v2 ^^^ q.1.2)) fun r => Result.ok ((q.1, r.1), r.2) := by
  simp only [mask_pair, lift, Aeneas.Std.bind_ok]
  rfl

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

end byte_mask.Oracle.Spec

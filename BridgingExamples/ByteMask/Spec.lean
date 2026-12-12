import BridgingExamples.ByteMask.Aeneas
import Common.Result
import Common.Metadata

namespace byte_mask.Spec

open Aeneas Aeneas.Std BridgingExamples

/-- The one-byte zero buffer that `mask` passes to `fill_bytes`. -/
def padBuf : Slice U8 := (Array.repeat 1#usize 0#u8).to_slice

/-- The pad that `mask` reads from the answer `b` of `fill_bytes`: the first byte of the one-byte
zero array written back from `b` by `Array.from_slice`. If `b` is one byte, this is that byte.
The Aeneas model of `fill_bytes` can return a slice of any length, so `padOf` also covers other
lengths, as the extracted code does. See https://github.com/AeneasVerif/aeneas/issues/1566. -/
def padOf (b : Slice U8) : U8 := (Array.from_slice (Array.repeat 1#usize 0#u8) b)[0]!

/-- `(padOf b, v ^^^ padOf b)`: the pad and the masked byte that `mask` returns on `v` when
`fill_bytes` answers `b`. -/
def maskOut (v : U8) (b : Slice U8) : U8 × U8 := (padOf b, v ^^^ padOf b)

/-- The spec of `mask`, for every generator `inst`. `mask` calls `inst.fill_bytes rng padBuf` once.
If the call returns `ok (rng1, b)`, then `mask` returns `ok (maskOut v b, rng1)`. If the call fails
or diverges, then `mask` fails or diverges in the same way. The code after the call never fails.

In the usual case, `b` is one byte `x`, and `mask` returns `ok ((x, v ^^^ x), rng1)`: the pad `x`
and the masked byte. `padOf` looks complicated because the Aeneas model of `fill_bytes` can return
a slice of any length (see `padOf`). -/
theorem mask_spec {R : Type} (inst : rand_core.RngCore R) (rng : R) (v : U8) :
    mask inst rng v = (fun (rng1, b) => (maskOut v b, rng1)) <$> inst.fill_bytes rng padBuf := by
  simp only [mask, lift, Array.to_slice_mut, Aeneas.Std.bind_ok, uncurry_eq]
  refine bind_eq_map_of_spec _ fun p => ?_
  simp [Array.index_usize, maskOut, padOf]

/-- `unmask pad masked` returns `masked ^^^ pad`. -/
@[step]
theorem unmask_spec (pad masked : U8) : unmask pad masked ⦃ r => r = masked ^^^ pad ⦄ := by
  simp [unmask]

/-- `unmask pad (v ^^^ pad)` returns `v`. -/
@[spec_for unmask]
theorem unmask_mask (pad v : U8) : unmask pad (v ^^^ pad) = Result.ok v := by
  simp [unmask, UScalar.eq_equiv]

end byte_mask.Spec

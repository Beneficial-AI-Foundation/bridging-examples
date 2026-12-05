import BridgingExamples.ByteMask.Aeneas
import Common.Result
import Common.Metadata

namespace byte_mask.Spec

open Aeneas Aeneas.Std BridgingExamples

/-- The one-byte zero buffer that `mask` passes to `fill_bytes`. -/
def padBuf : Slice U8 := (Array.repeat 1#usize 0#u8).to_slice

/-- The pad that `mask` reads from the answer `b` of `fill_bytes`: the first byte of the one-byte
zero array written back from `b` by `Array.from_slice`. -/
def padOf (b : Slice U8) : U8 := (Array.from_slice (Array.repeat 1#usize 0#u8) b)[0]!

/-- `(padOf b, v ^^^ padOf b)`: the pad and the masked byte that `mask` returns on `v` when
`fill_bytes` answers `b`. -/
def maskOut (v : U8) (b : Slice U8) : U8 × U8 := (padOf b, v ^^^ padOf b)

/-- For every generator `inst`, `mask inst rng v` is `inst.fill_bytes rng padBuf` with its answer
`(rng1, b)` mapped to `(maskOut v b, rng1)`. A failure or divergence of `fill_bytes` is the result
of `mask`. -/
@[spec_for mask]
theorem mask_eq_map {R : Type} (inst : rand_core.RngCore R) (rng : R) (v : U8) :
    mask inst rng v = (fun p => (maskOut v p.2, p.1)) <$> inst.fill_bytes rng padBuf := by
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

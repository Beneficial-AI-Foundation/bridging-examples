import BridgingExamples.MaskPair.Aeneas
import BridgingExamples.MaskPair.Lemmas
import Common.Metadata

/-! Specs of the extracted `mask` and `mask_pair`, shared by the Oracle and Entropy bridges. -/

namespace mask_pair.Spec

open Aeneas Aeneas.Std BridgingExamples mask_pair.Lemmas

/-- The one-byte buffer that `mask` passes to `fill_bytes`. -/
def padBuf : Slice U8 := (Array.repeat 1#usize 0#u8).to_slice

theorem padBuf_length : padBuf.length = 1 := rfl

/-- The pad that `mask` reads from the answer `b` of `fill_bytes`. If `b` does not have one byte,
`Array.from_slice` keeps the zero buffer, so the pad is `0`. -/
def padOf (b : Slice U8) : U8 :=
  if b.val.length = 1 then b.val[0]! else 0#u8

/-- What `mask` returns on `v` when `fill_bytes` answers `b`: the pad and the masked byte. -/
def maskOut (v : U8) (b : Slice U8) : U8 × U8 := (padOf b, v ^^^ padOf b)

/-- For every generator `inst`, `mask inst rng v` calls `fill_bytes` once on `padBuf`, and returns
`maskOut v` of its answer and the state that `fill_bytes` returns. Failures and divergence of
`fill_bytes` pass through. -/
@[spec_for mask]
theorem mask_eq_map {R : Type} (inst : rand_core.RngCore R) (rng : R) (v : U8) :
    mask inst rng v = (fun p => (maskOut v p.2, p.1)) <$> inst.fill_bytes rng padBuf := by
  simp only [mask, lift, Array.to_slice_mut, Aeneas.Std.bind_ok, uncurry_eq]
  refine bind_eq_map_of_spec _ fun p => ?_
  step
  by_cases h : p.2.val.length = 1 <;> simp [i_post, maskOut, padOf, Array.from_slice, h]

/-- `mask_pair` is two calls of `mask` on one generator. If the first call succeeds with `q`, the
second call starts from the state `q.2`, and its input is `v2 ^^^ q.1.2`, where `q.1.2` is the
masked byte of the first call. If the first call fails or diverges, so does `mask_pair`. -/
@[spec_for mask_pair]
theorem mask_pair_eq {R : Type} (inst : rand_core.RngCore R) (rng : R) (v1 v2 : U8) :
    mask_pair inst rng v1 v2 =
      Aeneas.Std.bind (mask inst rng v1) fun q =>
        Aeneas.Std.bind (mask inst q.2 (v2 ^^^ q.1.2)) fun r => Result.ok ((q.1, r.1), r.2) := by
  simp only [mask_pair, lift, Aeneas.Std.bind_ok]
  rfl

end mask_pair.Spec

import BridgingExamples.ByteMask.Aeneas
import Common.Result
import Common.Metadata

namespace byte_mask.Entropy.Spec

open Aeneas Aeneas.Std BridgingExamples

/-- Let `buffer` be the one-byte buffer `[0u8; 1]`. If `fill_bytes` fills `buffer` with the byte
`pad` and leaves the state `stateRng'`, then `mask` returns `(pad, value ^^^ pad)` and
`stateRng'`. -/
theorem mask_spec {R : Type} (rngCore : rand_core.RngCore R) (stateRng stateRng' : R)
    (value pad : U8) (filled : Slice U8) :
    let buffer := (Array.repeat 1#usize 0#u8).to_slice
    rngCore.fill_bytes stateRng buffer = Result.ok (stateRng', filled) → filled.val = [pad] →
      mask rngCore stateRng value = Result.ok ((pad, value ^^^ pad), stateRng') := by
  intro buffer hfill hpad
  simp only [buffer] at hfill
  simp only [mask, lift, Array.to_slice_mut, Aeneas.Std.bind_ok, uncurry_eq, hfill]
  simp [Array.from_slice, Array.index_usize, hpad]

/-- The pad that `mask` reads from the buffer `filled` that `fill_bytes` returns. If `filled` does
not have one byte, `Array.from_slice` keeps the zero buffer, so the pad is `0`. -/
def padOf (filled : Slice U8) : U8 :=
  if filled.val.length = 1 then filled.val[0]! else 0#u8

/-- For every generator, `mask` calls `fill_bytes` once on the buffer `[0u8; 1]`, and returns the
pad read from the filled buffer, `value ^^^ pad` and the state that `fill_bytes` returns. The
proof is the demonic spec of the rest of `mask`: for every answer of `fill_bytes`, the rest returns
this triple (`bind_eq_map_of_spec`, then `step`). -/
theorem mask_eq_map {R : Type} (rngCore : rand_core.RngCore R) (stateRng : R) (value : U8) :
    mask rngCore stateRng value =
      (fun p => ((padOf p.2, value ^^^ padOf p.2), p.1)) <$>
        rngCore.fill_bytes stateRng (Array.repeat 1#usize 0#u8).to_slice := by
  simp only [mask, lift, Array.to_slice_mut, Aeneas.Std.bind_ok, uncurry_eq]
  refine bind_eq_map_of_spec _ fun p => ?_
  step*
  by_cases h : p.2.val.length = 1 <;> simp [i_post, padOf, Array.from_slice, h]

/-- `mask_pair` is two calls of `mask` on one generator: the second call starts from the state that
the first returns, and its value is `v2 ^^^ masked`, where `masked` is the masked byte of the first
call. This is the composite of `Bridge.mask_twice_bridge`, with `value' := fun y => v2 ^^^ y.2`. -/
@[spec_for mask_pair]
theorem mask_pair_eq {R : Type} (rngCore : rand_core.RngCore R) (stateRng : R) (v1 v2 : U8) :
    mask_pair rngCore stateRng v1 v2 =
      Aeneas.Std.bind (mask rngCore stateRng v1) fun q =>
        Aeneas.Std.bind (mask rngCore q.2 (v2 ^^^ q.1.2)) fun r => Result.ok ((q.1, r.1), r.2) := by
  simp only [mask_pair, lift, Aeneas.Std.bind_ok]
  rfl

/-- `unmask` returns `masked ^^^ pad`. -/
@[step]
theorem unmask_spec (pad masked : U8) :
    unmask pad masked ⦃ value => value = masked ^^^ pad ⦄ := by
  simp [unmask]

end byte_mask.Entropy.Spec

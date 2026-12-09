import BridgingExamples.BlockRng.Aeneas
import Common.Result
import Common.Oracle.SkipTape

namespace block_rng.Spec

open Aeneas Aeneas.Std BridgingExamples BridgingExamples.Oracle

/-- The 4 bytes of a word in little-endian order, as `u32::to_le_bytes` writes them. -/
def wordBytes (w : U32) : List U8 := w.bv.toLEBytes.map (@UScalar.mk UScalarTy.U8)

@[simp] theorem wordBytes_length (w : U32) : (wordBytes w).length = 4 := by
  simp [wordBytes]

/-- The bytes of a list of words, in order. -/
def wordsBytes (ws : List U32) : List U8 := ws.flatMap wordBytes

@[simp] theorem wordsBytes_nil : wordsBytes [] = [] := rfl

@[simp] theorem wordsBytes_append (a b : List U32) :
    wordsBytes (a ++ b) = wordsBytes a ++ wordsBytes b := by
  simp [wordsBytes]

@[simp] theorem wordsBytes_cons (w : U32) (ws : List U32) :
    wordsBytes (w :: ws) = wordBytes w ++ wordsBytes ws := by
  simp [wordsBytes]

@[simp] theorem wordsBytes_length (ws : List U32) : (wordsBytes ws).length = 4 * ws.length := by
  induction ws with
  | nil => rfl
  | cons w ws ih => simp [ih]; ring

/-- The first `4 * j` bytes are the bytes of the first `j` words. -/
theorem wordsBytes_take_mul (ws : List U32) (j : ℕ) :
    (wordsBytes ws).take (4 * j) = wordsBytes (ws.take j) := by
  induction ws generalizing j with
  | nil => simp
  | cons w ws ih =>
    cases j with
    | zero => simp
    | succ j =>
      rw [List.take_succ_cons, wordsBytes_cons, wordsBytes_cons, ← ih,
        show 4 * (j + 1) = (wordBytes w).length + 4 * j by simp; ring, List.take_append]
      simp

/-- Writing `w` at the end of `A` in `A ++ B` replaces the first bytes of `B`. -/
theorem setSlice!_append {α : Type} (A B w : List α) (h : w.length ≤ B.length) :
    (A ++ B).setSlice! A.length w = A ++ (w ++ B.drop w.length) := by
  unfold List.setSlice!
  simp only [List.length_append, Nat.add_sub_cancel_left, min_eq_left h, List.take_left',
    List.take_of_length_le (le_refl _), List.drop_append, List.append_assoc]
  simp

/-- Writing a suffix of the right length at `r` replaces the rest of the list. -/
theorem setSlice!_suffix {α : Type} (D w : List α) (r : ℕ) (hr : r ≤ D.length)
    (hw : w.length = D.length - r) : D.setSlice! r w = D.take r ++ w := by
  have hA : (D.take r).length = r := by simp; omega
  have := setSlice!_append (D.take r) (D.drop r) w (by simp; omega)
  rw [List.take_append_drop, hA] at this
  rw [this, List.drop_eq_nil_of_le (by simp; omega), List.append_nil]

/-- The words before `j + 1` are the words before `j` and the word at `j`. -/
theorem wordsBytes_take_succ (ws : List U32) (j : ℕ) (hj : j < ws.length) :
    wordsBytes (ws.take (j + 1)) = wordsBytes (ws.take j) ++ wordBytes ws[j] := by
  rw [← List.take_append_getElem hj, wordsBytes_append]
  simp

/-- `fill_via_chunks_loop` writes the bytes of the words `src[i..num_chunks]` at the offsets
`4 * i ..` of `dest`. -/
theorem fill_via_chunks_loop_spec (src : Slice U32) (dest0 dest : Slice U8) (num_chunks i : Usize)
    (hn : num_chunks.val ≤ src.length) (hk : 4 * num_chunks.val ≤ dest0.length)
    (hi : i.val ≤ num_chunks.val) (hl : dest.length = dest0.length)
    (hd : dest.val = wordsBytes (src.val.take i.val) ++ dest0.val.drop (4 * i.val)) :
    fill_via_chunks_loop src dest num_chunks i ⦃ d =>
      d.length = dest0.length ∧
      d.val = wordsBytes (src.val.take num_chunks.val) ++ dest0.val.drop (4 * num_chunks.val) ⦄ := by
  unfold fill_via_chunks_loop
  apply loop.spec_decr_nat (fun p => num_chunks.val - p.2.val)
    (fun p => p.2.val ≤ num_chunks.val ∧ p.1.length = dest0.length ∧
      p.1.val = wordsBytes (src.val.take p.2.val) ++ dest0.val.drop (4 * p.2.val))
  · rintro ⟨d, j⟩ ⟨hj, hdl, hdv⟩
    simp only [fill_via_chunks_loop.body]
    split
    · step*
      simp only at hj hdl hdv
      have hj' : j.val < src.length := by scalar_tac
      have hw : s2.val = wordBytes src.val[j.val] := by
        simp [s2_post, s1_post, bytes_post, i1_post, wordBytes]
      have hlen : (wordsBytes (src.val.take j.val)).length = 4 * j.val := by
        simp only [Slice.length] at hj'
        simp; omega
      refine ⟨by scalar_tac, by simp [s_post2, hdl], ?_, by scalar_tac⟩
      rw [s_post2, Slice.setSlice!_val, hdv, hw,
        show i2.val = (wordsBytes (src.val.take j.val)).length by rw [hlen, i2_post]; ring,
        setSlice!_append _ _ _ (by simp; scalar_tac),
        show i4.val = j.val + 1 by scalar_tac, wordsBytes_take_succ _ _ hj',
        show 4 * (j.val + 1) = 4 * j.val + 4 by ring, ← List.drop_drop]
      simp
    · simp only [WP.spec_ok]
      have : j.val = num_chunks.val := by scalar_tac
      rw [this] at hdv
      exact ⟨hdl, hdv⟩
  · exact ⟨hi, hl, hd⟩

/-- `fill_via_chunks_loop_spec` from the start of the loop. -/
@[step]
theorem fill_via_chunks_loop_spec0 (src : Slice U32) (dest : Slice U8) (num_chunks : Usize)
    (hn : num_chunks.val ≤ src.length) (hk : 4 * num_chunks.val ≤ dest.length) :
    fill_via_chunks_loop src dest num_chunks 0#usize ⦃ d =>
      d.length = dest.length ∧
      d.val = wordsBytes (src.val.take num_chunks.val) ++ dest.val.drop (4 * num_chunks.val) ⦄ :=
  fill_via_chunks_loop_spec src dest dest num_chunks 0#usize hn hk (by simp) rfl (by simp)

/-- The bytes after the first `4 * j` are the bytes of the words after the first `j`. -/
theorem wordsBytes_drop_mul (ws : List U32) (j : ℕ) :
    (wordsBytes ws).drop (4 * j) = wordsBytes (ws.drop j) := by
  induction ws generalizing j with
  | nil => simp
  | cons w ws ih =>
    cases j with
    | zero => simp
    | succ j =>
      rw [List.drop_succ_cons, wordsBytes_cons, ← ih,
        show 4 * (j + 1) = (wordBytes w).length + 4 * j by simp; ring, List.drop_append]
      simp

/-- The arithmetic of `fill_via_chunks` when the last word fills only part of `dest`. -/
theorem fill_via_chunks_arith_partial (k m c n i6 i7 : ℕ) (hc : c = k / 4) (hcm : c < m)
    (hn : n = k - 4 * c) (hpos : 0 < n) (h6 : i6 = c + 1) (h7 : i7 = 4 * c + n) :
    i7 = min k (4 * m) ∧ i6 = min ((k + 3) / 4) m ∧ n < 4 ∧ i7 = k := by
  omega

/-- `fill_via_chunks src dest` fills the first `f = min dest.length (4 * src.length)` bytes of
`dest` with the bytes of `src`, leaves the rest of `dest`, and returns the number
`min ((dest.length + 3) / 4) src.length` of words consumed and `f`. -/
@[step]
theorem fill_via_chunks_spec (src : Slice U32) (dest : Slice U8) :
    fill_via_chunks src dest ⦃ p d =>
      d.length = dest.length ∧
      p.2.val = min dest.length (4 * src.length) ∧
      p.1.val = min ((dest.length + 3) / 4) src.length ∧
      d.val = (wordsBytes src.val).take p.2.val ++ dest.val.drop p.2.val ⦄ := by
  unfold fill_via_chunks
  have hdl : dest.len.val = dest.length := by simp
  have hsl : src.len.val = src.length := by simp
  step*
  by_cases hlt : i1 < src.len <;> simp only [hlt, ↓reduceIte]
  · step*
    · -- The last word fills only part of `dest`.
      have f1 : num_chunks.val = dest.length / 4 := by rw [num_chunks_post, hdl]
      have f2 : num_chunks.val < src.length := by scalar_tac
      have f3 : n.val = dest.length - 4 * num_chunks.val := by
        have : dest1.len.val = dest.length := by simp [dest1_post]
        rw [n_post, this, byte_len_post, Nat.mul_comm]
      have f4 : 0 < n.val := by scalar_tac
      have f7 : i7.val = 4 * num_chunks.val + n.val := by rw [i7_post, byte_len_post]; ring
      obtain ⟨g7, g6, hn4, hk7⟩ := fill_via_chunks_arith_partial _ _ _ _ _ _ f1 f2 f3 f4 i6_post f7
      have hw : s2.val = (wordBytes src.val[num_chunks.val]).take n.val := by
        simp [s2_post, s1_post, bytes_post, i5_post, wordBytes, List.slice]
      have hA : (wordsBytes (src.val.take num_chunks.val)).length = byte_len.val := by
        have : num_chunks.val ≤ src.val.length := f2.le
        simp only [wordsBytes_length, List.length_take, byte_len_post]; omega
      have hB : (dest.val.drop (4 * num_chunks.val)).length = n.val := by
        rw [List.length_drop, f3]
      refine ⟨by simp [Slice.length, s_post2, dest1_post], g7, g6, ?_⟩
      rw [s_post2, dest1_post1, hw, ← hA,
        setSlice!_append _ _ _ (by rw [hB]; simp),
        List.drop_eq_nil_of_le (by rw [hB, List.length_take, wordBytes_length]; omega),
        f7, List.take_add, wordsBytes_take_mul, wordsBytes_drop_mul,
        List.drop_eq_getElem_cons (by simpa [Slice.length] using f2), wordsBytes_cons,
        List.take_append_of_le_length (by simp; omega),
        List.drop_eq_nil_of_le (show dest.val.length ≤ 4 * num_chunks.val + n.val from by
          change dest.length ≤ _
          omega)]
      simp
    · -- `dest` ends at a word boundary.
      have f1 : num_chunks.val = dest.length / 4 := by rw [num_chunks_post, hdl]
      have f2 : num_chunks.val < src.length := by scalar_tac
      have f3 : dest.length - 4 * num_chunks.val = 0 := by
        have : dest1.len.val = dest.length := by simp [dest1_post]
        have : n.val = 0 := by scalar_tac
        rw [n_post, ‹dest1.len.val = dest.length›, byte_len_post] at this; omega
      have hb : byte_len.val = 4 * num_chunks.val := by rw [byte_len_post]; ring
      refine ⟨dest1_post, by rw [hb]; omega, by omega, ?_⟩
      rw [dest1_post1, hb, wordsBytes_take_mul]
  · step*
    -- `src` runs out before `dest`.
    have f1 : src.length ≤ dest.length / 4 := by scalar_tac
    have hb : byte_len.val = 4 * src.length := by rw [byte_len_post, hsl]; ring
    refine ⟨dest1_post, by rw [hb]; omega, by rw [hsl]; omega, ?_⟩
    rw [dest1_post1, hb, hsl, wordsBytes_take_mul]

/-! ## The key stream of `BlockRng` -/

section KeyStream

variable {R : Type}

/-- The bytes of the next `m` blocks of the core from the state `c`, where `g c` is the next
state and the block that `generate` returns. -/
def coreBytes (g : R → R × Std.Array U32 64#usize) : R → ℕ → List U8
  | _, 0 => []
  | c, m + 1 => wordsBytes (g c).2.val ++ coreBytes g (g c).1 m

/-- The unread bytes of `self`: the rest of the buffer, then the next `m` blocks. -/
def unread (g : R → R × Std.Array U32 64#usize) (self : BlockRng R) (m : ℕ) : List U8 :=
  wordsBytes (self.results.val.drop self.index.val) ++ coreBytes g self.core m

/-- `KeyStreamRel g self tape`: the index of `self` is in the buffer, and `tape` is a prefix of
the unread key stream of `self`. -/
def KeyStreamRel (g : R → R × Std.Array U32 64#usize) (self : BlockRng R) (tape : List U8) :
    Prop :=
  self.index.val ≤ 64 ∧ ∃ m, tape <+: unread g self m

/-- If `generate` returns `g c` from the core state `c` for every buffer, then
`generate_and_set` with the index 0 refills the buffer with the next block. -/
theorem generate_and_set_eq (inst : BlockRngCore R) (g : R → R × Std.Array U32 64#usize)
    (hgen : ∀ c res, inst.generate c res = Result.ok (g c)) (self : BlockRng R) :
    BlockRng.generate_and_set inst self 0#usize =
      Result.ok { results := (g self.core).2, index := 0#usize, core := (g self.core).1 } := by
  simp [BlockRng.generate_and_set, hgen, massert, lift, Std.Array.to_slice]

/-- The state after the refill check of `fill_bytes`: a new block if the buffer is used up. -/
def refill (g : R → R × Std.Array U32 64#usize) (self : BlockRng R) : BlockRng R :=
  if 64 ≤ self.index.val then { results := (g self.core).2, index := 0#usize, core := (g self.core).1 }
  else self

theorem refill_index_lt (g : R → R × Std.Array U32 64#usize) (self : BlockRng R)
    (h : self.index.val ≤ 64) : (refill g self).index.val < 64 := by
  unfold refill
  split
  · simp
  · omega

/-- A refill moves one block of the core into the buffer, and keeps the unread key stream. -/
theorem unread_refill (g : R → R × Std.Array U32 64#usize) (self : BlockRng R) (m : ℕ) :
    (64 ≤ self.index.val → unread g self (m + 1) = unread g (refill g self) m) ∧
    (self.index.val < 64 → refill g self = self) := by
  refine ⟨fun h => ?_, fun h => by simp [refill, Nat.not_le.2 h]⟩
  have : self.results.val.drop self.index.val = [] :=
    List.drop_eq_nil_of_le (by simp; omega)
  simp only [unread, refill, h, ↓reduceIte, this, coreBytes]
  simp

/-- One iteration of `fill_bytes` when `dest` is not full: refill if needed, then
`fill_via_chunks` on the rest of the buffer and the rest of `dest`. -/
theorem fill_bytes_loop_body_spec (inst : BlockRngCore R) (g : R → R × Std.Array U32 64#usize)
    (hgen : ∀ c res, inst.generate c res = Result.ok (g c))
    (self : BlockRng R) (d : Slice U8) (r : Usize) (hr : r.val < d.length)
    (hidx : self.index.val ≤ 64) :
    BlockRng.fill_bytes_loop.body inst self d r ⦃ x =>
      ∃ (self' : BlockRng R) (d' : Slice U8) (r' : Usize), x = ControlFlow.cont (self', d', r') ∧
        self'.core = (refill g self).core ∧ self'.results = (refill g self).results ∧
        self'.index.val = (refill g self).index.val +
          min ((d.length - r.val + 3) / 4) (64 - (refill g self).index.val) ∧
        r'.val = r.val + min (d.length - r.val) (4 * (64 - (refill g self).index.val)) ∧
        d'.length = d.length ∧
        d'.val = d.val.take r.val ++
          ((wordsBytes ((refill g self).results.val.drop (refill g self).index.val)).take
              (r'.val - r.val) ++ d.val.drop r'.val) ⦄ := by
  unfold BlockRng.fill_bytes_loop.body
  have hdl : d.len.val = d.length := by simp
  simp only [show r < d.len by scalar_tac, ↓reduceIte]
  have hs : (lift self.results.to_slice : Result (Slice U32)) = Result.ok self.results.to_slice := rfl
  have hrefill : (if self.index ≥ self.results.to_slice.len then
      BlockRng.generate_and_set inst self 0#usize else Result.ok self) =
      Result.ok (refill g self) := by
    by_cases h : 64 ≤ self.index.val
    · rw [ite_eq_left_of_eq_true _ _ (eq_true (by scalar_tac)), generate_and_set_eq inst g hgen]
      simp [refill, h]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false (by scalar_tac))]
      simp [refill, h]
  simp only [hs, Aeneas.Std.bind_ok, hrefill]
  have hi1 := refill_index_lt g self hidx
  step*
  have hs1 : s1.length = 64 - (refill g self).index.val := by rw [s1_post1]; simp
  have hf : filled_u8.val = min (d.length - r.val) (4 * (64 - (refill g self).index.val)) := by
    rw [consumed_u32_post1, s2_post1, hs1]
  refine ⟨_, _, _, rfl, rfl, rfl, ?_, ?_, ?_, ?_⟩
  · simp only
    rw [i2_post, consumed_u32_post2, s2_post1, hs1]
  · rw [read_len1_post, hf]
  · simp [Slice.length, s2_post2]
  · have hw : (s3.val).length = d.val.length - r.val := by
      have := consumed_u32_post
      simp only [Slice.length, s2_post, List.length_drop] at this
      exact this
    rw [s2_post2, setSlice!_suffix _ _ _ (le_of_lt hr) hw, consumed_u32_post3, s1_post, s2_post,
      show read_len1.val - r.val = filled_u8.val by rw [read_len1_post]; omega,
      List.drop_drop, read_len1_post]
    simp

/-- If `l` is a prefix of `A ++ B`, `n ≤ A.length` and `n ≤ l.length`, then the first `n` elements
of `l` are the first `n` elements of `A`. -/
theorem take_of_prefix_append {α : Type} {l A B : List α} (h : l <+: A ++ B) (n : ℕ)
    (hA : n ≤ A.length) (hl : n ≤ l.length) : l.take n = A.take n := by
  rw [List.prefix_iff_eq_take.1 h, List.take_take, min_eq_left hl,
    List.take_append_of_le_length hA]

/-- The bytes of the buffer after `i + c` words are those after `i` words without `4 * c`. -/
theorem unread_drop (g : R → R × Std.Array U32 64#usize) (self : BlockRng R) (i : Usize) (c : ℕ)
    (hi : i.val = self.index.val + c) (hle : self.index.val + c ≤ 64) (m : ℕ) :
    unread g { self with index := i } m = (unread g self m).drop (4 * c) := by
  have hlen : (wordsBytes (self.results.val.drop self.index.val)).length ≥ 4 * c := by
    simp; omega
  simp only [unread, List.drop_append_of_le_length hlen, wordsBytes_drop_mul, List.drop_drop, hi]

/-- The invariant of the loop of `fill_bytes`, for a call on `dest0` that reads the tape `T`:
`r` bytes are filled with the first bytes of `T`, `r` is a multiple of 4 unless `dest0` is full,
and the rest of `T` after `roundUp4 r` bytes is a prefix of the unread key stream. -/
def LoopInv (g : R → R × Std.Array U32 64#usize) (T : List U8) (dest0 : Slice U8)
    (x : BlockRng R × Slice U8 × Usize) : Prop :=
  x.2.2.val ≤ dest0.length ∧ x.2.1.length = dest0.length ∧
  (x.2.2.val < dest0.length → x.2.2.val % 4 = 0) ∧ x.1.index.val ≤ 64 ∧
  (∃ m, T.drop (roundUp4 x.2.2.val) <+: unread g x.1 m) ∧
  x.2.1.val = T.take x.2.2.val ++ dest0.val.drop x.2.2.val

/-- The loop of `fill_bytes` fills `dest0` with the first bytes of `T` and leaves a state whose
unread key stream starts with `T` without its first `roundUp4 dest0.length` bytes. -/
theorem fill_bytes_loop_spec (inst : BlockRngCore R) (g : R → R × Std.Array U32 64#usize)
    (hgen : ∀ c res, inst.generate c res = Result.ok (g c)) (T : List U8) (dest0 : Slice U8)
    (hT : roundUp4 dest0.length ≤ T.length) (self : BlockRng R) (d : Slice U8) (r : Usize)
    (hinv : LoopInv g T dest0 (self, d, r)) :
    BlockRng.fill_bytes_loop inst self d r ⦃ self' d' =>
      d'.val = T.take dest0.length ∧ KeyStreamRel g self' (T.drop (roundUp4 dest0.length)) ⦄ := by
  have hL : dest0.length ≤ T.length := le_trans (le_roundUp4 _) hT
  unfold BlockRng.fill_bytes_loop
  apply loop.spec_decr_nat (fun p => dest0.length - p.2.2.val) (LoopInv g T dest0)
  · rintro ⟨self, d, r⟩ ⟨hrL, hdl, h4, hidx, ⟨m, hm⟩, hdv⟩
    simp only at hrL hdl h4 hidx hm hdv
    by_cases hlt : r.val < dest0.length
    · have hr4 := h4 hlt
      have hround : roundUp4 r.val = r.val := by unfold roundUp4; omega
      rw [hround] at hm
      -- The tape after `r` is a prefix of the key stream after the refill.
      obtain ⟨m1, hm1⟩ : ∃ m1, T.drop r.val <+: unread g (refill g self) m1 := by
        by_cases h64 : 64 ≤ self.index.val
        · cases m with
          | zero =>
            have : self.results.val.drop self.index.val = [] :=
              List.drop_eq_nil_of_le (by simp; omega)
            have hnil : unread g self 0 = [] := by simp [unread, this, coreBytes]
            rw [hnil] at hm
            have := hm.length_le
            simp at this
            omega
          | succ m1 => exact ⟨m1, by rw [← (unread_refill g self m1).1 h64]; exact hm⟩
        · exact ⟨m, by rw [(unread_refill g self m).2 (by omega)]; exact hm⟩
      apply WP.spec_mono (fill_bytes_loop_body_spec inst g hgen self d r (by omega) hidx)
      rintro x ⟨self', d', r', rfl, hc, hres, hix, hr', hdl', hdv'⟩
      have hi1 := refill_index_lt g self hidx
      set i1 := (refill g self).index.val with hi1def
      set f := min (dest0.length - r.val) (4 * (64 - i1)) with hfdef
      set c := min ((dest0.length - r.val + 3) / 4) (64 - i1) with hcdef
      rw [hdl] at hix hr'
      have hf1 : 1 ≤ f := by omega
      have hr'L : r'.val ≤ dest0.length := by omega
      have hround' : roundUp4 r'.val = r.val + 4 * c := by unfold roundUp4; omega
      have hself' : self' = { refill g self with index := self'.index } := by
        cases self'; simp_all
      have hTr : (T.take r.val).length = r.val := by simp; omega
      have hW : (wordsBytes ((refill g self).results.val.drop i1)).length = 4 * (64 - i1) := by
        simp
      have hm1' : T.drop r.val <+: wordsBytes ((refill g self).results.val.drop i1) ++
          coreBytes g (refill g self).core m1 := hm1
      dsimp only [LoopInv]
      refine ⟨⟨hr'L, by rw [hdl', hdl], fun h => by omega, by omega, ⟨m1, ?_⟩, ?_⟩, by omega⟩
      · rw [hround', hself', unread_drop g (refill g self) self'.index c (by omega) (by omega),
          ← List.drop_drop]
        exact hm1.drop _
      · have e1 : (T.take r.val ++ dest0.val.drop r.val).drop r'.val = dest0.val.drop r'.val := by
          rw [List.drop_append, List.drop_eq_nil_of_le (by rw [hTr]; omega), hTr, List.drop_drop,
            List.nil_append]
          congr 1
          omega
        have e2 : (wordsBytes ((refill g self).results.val.drop i1)).take f =
            (T.drop r.val).take f :=
          (take_of_prefix_append hm1' f (by rw [hW]; omega) (by simp; omega)).symm
        rw [hdv', hdv, List.take_left' hTr, show r'.val - r.val = f by omega, e1, e2,
          ← List.append_assoc, ← List.take_add, show r.val + f = r'.val by omega]
    · -- `dest` is full: the loop ends.
      have hrL' : r.val = dest0.length := by omega
      unfold BlockRng.fill_bytes_loop.body
      simp only [show ¬ r < d.len by scalar_tac, ↓reduceIte, WP.spec_ok]
      refine ⟨?_, hidx, m, by rw [← hrL']; exact hm⟩
      rw [hdv, hrL', List.drop_eq_nil_of_le (le_refl _)]
      simp
  · exact hinv

/-- Let:
* `g : R → R × Array U32 64` with `inst.generate c res = ok (g c)` for every `c` and `res`;
* `KeyStreamRel g self T`: the index of `self` is at most 64 and `T` is a prefix of the unread
  key stream of `self`;
* `dest` be a buffer of `L` bytes with `roundUp4 L ≤ T.length`.

Theorem: `fill_bytes inst self dest` succeeds, fills `dest` with the first `L` bytes of `T`, and
returns a state `self'` with `KeyStreamRel g self' (T.drop (roundUp4 L))`. -/
theorem fill_bytes_spec (inst : BlockRngCore R) (g : R → R × Std.Array U32 64#usize)
    (hgen : ∀ c res, inst.generate c res = Result.ok (g c)) (self : BlockRng R) (T : List U8)
    (hrel : KeyStreamRel g self T) (dest : Slice U8) (hT : roundUp4 dest.length ≤ T.length) :
    BlockRng.fill_bytes inst self dest ⦃ self' d' =>
      d'.val = T.take dest.length ∧ KeyStreamRel g self' (T.drop (roundUp4 dest.length)) ⦄ := by
  obtain ⟨hidx, m, hm⟩ := hrel
  unfold BlockRng.fill_bytes
  refine fill_bytes_loop_spec inst g hgen T dest hT self dest 0#usize
    ⟨by simp, rfl, fun _ => by simp, hidx, ⟨m, by simpa [roundUp4] using hm⟩, by simp⟩

end KeyStream

end block_rng.Spec

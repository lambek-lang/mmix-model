import MMIXWare.Mmo.Emit

namespace MMIXWare
open MMIX MmoParser MmoEmitter

private structure Cursor {α : Type} (a : Array α) (i : Nat) (xs : List α) : Prop where
  size : a.size = i + xs.length
  rest : a.toList.drop i = xs

namespace Cursor
variable {α : Type} {a : Array α} {i : Nat} {x : α} {xs : List α}

private theorem head (h : Cursor a i (x :: xs)) (d : α) : a.getD i d = x := by
  rw [Array.getD_eq_getD_getElem?, ← Array.getElem?_toList,
    ← Nat.add_zero i, ← List.getElem?_drop, h.rest]
  rfl

private theorem next (h : Cursor a i (x :: xs)) : Cursor a (i+1) xs := by
  exact ⟨by rw [h.size, List.length_cons]; omega, by rw [← List.drop_drop, h.rest]; rfl⟩

private theorem skip {ys : List α} (h : Cursor a i (xs ++ ys)) :
    Cursor a (i+xs.length) ys := by
  exact ⟨by rw [h.size, List.length_append, Nat.add_assoc],
    by rw [← List.drop_drop, h.rest, List.drop_left]⟩

private theorem lt (h : Cursor a i (x :: xs)) : ¬ i ≥ a.size := by
  rw [h.size, List.length_cons]
  omega

end Cursor

private theorem bytes_len (ts : List UInt32) : (ts.flatMap bytes).length = 4*ts.length := by
  induction ts <;> simp [bytes, Width.byteWidth, *, Nat.mul_add, Nat.add_comm]

private theorem words_bytes {b : Array UInt8} {i : Nat} (ts : List UInt32)
    (h : Cursor b i (ts.flatMap bytes)) (a : Array UInt32) :
    words b a i ts.length = a ++ ts.toArray := by
  induction ts generalizing a i with
  | nil => simp [words]
  | cons t ts ih =>
    let x := t.toNat
    change Cursor b i ((x/256/256/256).toUInt8 :: (x/256/256).toUInt8 ::
      (x/256).toUInt8 :: x.toUInt8 :: ts.flatMap bytes) at h
    rw [List.length_cons, words]
    dsimp only
    rw [Nat.add_zero, h.head, h.next.head, h.next.next.head, h.next.next.next.head,
      ih h.next.next.next.next]
    have eq : (((x/256/256/256).toUInt8.toUInt32 * 256 + (x/256/256).toUInt8.toUInt32)
        * 256 + (x/256).toUInt8.toUInt32) * 256 + x.toUInt8.toUInt32 = t := by
      apply UInt32.toNat_inj.mp
      have := t.toNat_lt
      simp [x, UInt32.toNat_add, UInt32.toNat_mul, Nat.toUInt8]
      omega
    rw [eq]
    apply Array.toList_inj.mp
    simp

private theorem octa_split {w : Array UInt32} {i : Nat} {x : UInt64} {xs : List UInt32}
    (h : Cursor w i (split64 x ++ xs)) : octa w i = x := by
  simp only [split64, List.cons_append, List.nil_append] at h
  rw [octa, h.head, h.next.head]
  apply UInt64.toNat_inj.mp
  have := x.toNat_lt
  rw [show (2^32 : UInt64) = 4294967296 by decide]
  simp [UInt64.toNat_add, UInt64.toNat_mul, Nat.toUInt32]
  omega

private theorem split_len (xs : List UInt64) : (xs.flatMap split64).length = 2*xs.length := by
  induction xs <;> simp [*, split64, Nat.mul_add]

private theorem octas {w : Array UInt32} {i : Nat} {xs : List UInt64} {rest : List UInt32}
    (h : Cursor w i (xs.flatMap split64 ++ rest)) :
    (List.range xs.length).map (fun k => octa w (i+2*k)) = xs := by
  apply List.ext_getElem (by simp)
  intro k hk hk'
  simp only [List.getElem_map, List.getElem_range]
  have e := List.take_append_drop k xs
  rw [← e, List.flatMap_append, List.append_assoc] at h
  have t := h.skip
  rw [split_len, List.length_take, Nat.min_eq_left (Nat.le_of_lt hk'),
    List.drop_eq_getElem_cons hk', List.flatMap_cons, List.append_assoc] at t
  exact octa_split t

private def trailer (img : CanonicalImage) : List MmoRecord :=
  [.lop_post img.rG.val.toUInt8 img.postGlobals, .lop_stab #[], .lop_end 0]

private theorem parse_post (img : CanonicalImage) {w : Array UInt32} {i : Nat}
    (h : Cursor w i (img.postGlobals.toList.flatMap split64 ++ [0x980b0000, 0x980c0000]))
    (rs : List MmoRecord) :
    postamble w i img.rG.val rs = .ok ⟨rs.reverse ++ trailer img⟩ := by
  have g := img.hG_lo
  have e := h.skip
  rw [split_len, Array.length_toList, img.hPost] at e
  have size := e.size
  simp only [List.length_cons, List.length_nil] at size
  have last : w.size - 1 = i + 2*(256-img.rG.val) + 1 := by omega
  have vs := octas h
  rw [Array.length_toList, img.hPost] at vs
  unfold postamble
  simp only [show ¬(img.rG.val < 32 ∨ img.rG.val > 255) by omega,
    show ¬(i+2*(256-img.rG.val)+2 > w.size) by omega, ↓reduceIte,
    last, e.head, e.next.head,
    show (0x980c0000 : UInt32).toNat / 65536 = 0x980c by decide,
    show (0x980c0000 : UInt32).toUInt16 = 0 by decide,
    show (0 : UInt16).toNat = 0 by rfl, Nat.add_zero, ne_eq, not_true_eq_false,
    vs, Array.extract_empty_of_stop_le_start (Nat.le_refl _)]
  simp [size, trailer, pure, Except.pure]

private theorem parse_trailer (img : CanonicalImage) {w : Array UInt32} {i fuel : Nat}
    (h : Cursor w i ((trailer img).flatMap encodeRecord)) (rs : List MmoRecord) :
    parseBody w i [] rs (fuel+1) = .ok ⟨rs.reverse ++ trailer img⟩ := by
  let t := 0x980a0000 + img.rG.val.toUInt8.toUInt32
  have n : t.toNat = 0x980a0000 + img.rG.val := by
    have := img.rG.isLt
    simp [t, UInt32.toNat_add, Nat.toUInt8]
    omega
  have hi : t.toNat / 2^24 = 0x98 := by omega
  have op : (t.toNat/65536).toUInt8.toNat = 10 := by
    simp [Nat.toUInt8]; omega
  have lo : t.toUInt16.toNat = img.rG.val := by simp; omega
  change Cursor w i (t :: (img.postGlobals.toList.flatMap split64 ++ [0x980b0000, 0x980c0000])) at h
  rw [parseBody]
  simp only [h.lt, ↓reduceIte, h.head, hi, ne_eq, not_true_eq_false, op, lo]
  exact parse_post img h.next rs

/-- The suffix law is independent of the records already consumed.
Fuel counts remaining words, even for multi-word directives. -/
private def Parses (rs : List MmoRecord) : Prop :=
  ∀ {w i fuel}, Cursor w i (rs.flatMap encodeRecord) → w.size-i ≤ fuel →
    ∀ acc, parseBody w i [] acc fuel = .ok ⟨acc.reverse ++ rs⟩

private theorem parse_data (ts : List UInt32) {rs} (tail : Parses rs) :
    Parses (ts.map dataRecord ++ rs) := by
  induction ts with
  | nil => exact tail
  | cons t ts ih =>
    intro w i fuel h hf acc
    simp only [List.map_cons, List.cons_append, List.flatMap_cons] at h ⊢
    have pos : 0 < fuel := by
      have := h.size
      unfold dataRecord at this
      split at this <;> simp only [encodeRecord, List.length_append, List.length_cons] at this <;> omega
    cases fuel with
    | zero => omega
    | succ fuel =>
      by_cases q : t.toNat / 2^24 = 0x98
      · simp only [dataRecord, q, ↓reduceIte, encodeRecord, List.cons_append, List.nil_append] at h
        rw [parseBody, ite_eq_right h.lt]
        simp only [h.head, h.next.head]
        change parseBody w (i+1+1) [] (.lop_quote t :: acc) fuel = _
        have e := ih (fuel := fuel) h.next.next (by omega) (.lop_quote t :: acc)
        simpa only [dataRecord, q, ↓reduceIte, List.reverse_cons, List.append_assoc,
          List.cons_append, List.nil_append] using e
      · simp only [dataRecord, q, ↓reduceIte, encodeRecord, List.cons_append, List.nil_append] at h
        rw [parseBody, ite_eq_right h.lt]
        simp only [h.head, ite_eq_left (show t.toNat / 2^24 ≠ 0x98 from q)]
        have e := ih (fuel := fuel) h.next (by omega) (.tetra t :: acc)
        simpa only [dataRecord, q, ↓reduceIte, List.reverse_cons, List.append_assoc,
          List.cons_append, List.nil_append] using e

private theorem parse_segments (ss : List Segment) (img : CanonicalImage) :
    Parses (ss.flatMap Segment.records ++ trailer img) := by
  induction ss with
  | nil =>
    intro w i fuel h hf acc
    have lt := h.lt
    cases fuel with
    | zero => omega
    | succ n => exact parse_trailer img h acc
  | cons s ss ih =>
    intro w i fuel h hf acc
    simp only [List.flatMap_cons, Segment.records, List.cons_append, List.append_assoc,
      encodeRecord] at h ⊢
    have lt := h.lt
    cases fuel with
    | zero => omega
    | succ fuel =>
      rw [parseBody, ite_eq_right lt]
      have oct := octa_split h.next
      have e := parse_data s.words ih (fuel := fuel) h.next.skip (by change w.size-(i+1+2) ≤ _; omega)
        (.lop_loc s.base :: acc)
      simp only [List.reverse_cons, List.append_assoc, List.cons_append, List.nil_append] at e
      simp only [h.head]
      change parseBody w (i+1+2) [] (.lop_loc (0 * 2^56 + octa w (i+1)) :: acc) fuel = _
      rw [oct, UInt64.zero_mul, UInt64.zero_add]
      exact e

theorem parse_emit (img : CanonicalImage) :
    parseObject (emit img) = .ok (canonicalObject img) := by
  let rs := img.segments.flatMap Segment.records ++ trailer img
  let ts := (0x98090100 : UInt32) :: rs.flatMap encodeRecord
  let b := (ts.flatMap bytes).toArray
  have sz : b.size = 4*ts.length := by rw [show b.size = (ts.flatMap bytes).length by simp [b], bytes_len]
  have hw := words_bytes (b := b) (i := 0) ts ⟨by simp [b], by simp [b]⟩ #[]
  rw [Array.empty_append] at hw
  change parseObject ⟨b⟩ = _
  unfold parseObject
  simp only [ByteArray.size, sz, Nat.mul_mod_right, ne_eq, not_true_eq_false, ↓reduceIte,
    Nat.mul_div_cancel_left _ (by decide : 0 < 4), hw]
  have c : Cursor ts.toArray 0 ts := ⟨by simp, by simp⟩
  have e := parse_segments img.segments img c.next (Nat.le_refl _) [.lop_pre #[]]
  rw [c.head]
  change parseBody ts.toArray 1 [] [.lop_pre (ts.toArray.extract 1 1)] (ts.toArray.size-1) = _
  rw [Array.extract_empty_of_stop_le_start (Nat.le_refl _)]
  exact e

private theorem advance {p : UInt64} {n : Nat} (h : p.toNat + 4*(n+1) ≤ poolBase.toNat) :
    (p+4).toNat = p.toNat + 4 := by
  simp [UInt64.toNat_add, poolBase] at h ⊢
  omega

private theorem keep {p q : UInt64} {n : Nat} (m : Mem) (v : UInt64)
    (b : p.toNat + 4*(n+1) ≤ poolBase.toNat) (out : ¬(p.toNat ≤ q.toNat ∧ q.toNat < p.toNat+4)) :
    (m.writeBE .tetra p v).get q = m.get q := by
  apply Mem.write_preserves_outside
  rw [encodeBE_length]
  intro i hi eq
  subst q
  simp [Width.byteWidth, UInt64.toNat_add, UInt64.toNat_ofNat', poolBase] at hi out b
  omega

private theorem outside (s : Segment) (h : s.WF) (m : Mem) {p : UInt64} (out : ¬s.contains p) :
    (Segment.write m s).get p = m.get p := by
  obtain ⟨q, ts⟩ := s
  simp only [Segment.WF, Segment.contains, Segment.write] at *
  induction ts generalizing m q with
  | nil => rfl
  | cons t ts ih =>
    rw [List.length_cons] at h out
    have e := advance h.2
    rw [writeTetras, ih _ (q+4) (by omega) (by omega), keep _ _ h.2 (by omega)]

theorem CanonicalImageWF.empty_above {img : CanonicalImage} (h : CanonicalImageWF img)
    (p : UInt64) (hp : poolBase.toNat ≤ p.toNat) : img.toMem.get p = 0 := by
  suffices ∀ (ss : List Segment), (∀ s ∈ ss, s.WF) → ∀ m : Mem,
      (ss.foldl Segment.write m).get p = m.get p by
    rw [CanonicalImage.toMem, this _ h.layout, Mem.get_empty]
  intro ss
  induction ss with
  | nil => exact fun _ _ => rfl
  | cons s ss ih =>
    intro ok m
    have hs := ok s (by simp)
    rw [List.foldl_cons, ih (fun t ht => ok t (by simp [ht])), outside s hs]
    exact fun e => Nat.not_lt_of_ge (Nat.le_trans hs.2 hp) e.2

private theorem resolve_words (ts : List UInt32) (rs : List MmoRecord) (m : Mem) (p : UInt64)
    (ha : p.toNat % 4 = 0) (b : p.toNat + 4*ts.length ≤ poolBase.toNat)
    (fresh : ∀ q, p.toNat ≤ q.toNat → q.toNat < p.toNat + 4*ts.length → m.get q = 0) :
    ∃ q, resolve m p false (ts.map dataRecord ++ rs) =
      resolve (writeTetras m p ts) q false rs := by
  induction ts generalizing m p with
  | nil => exact ⟨p, rfl⟩
  | cons t ts ih =>
    rw [List.length_cons] at b fresh
    have e := advance b
    have empty : m.readBE .tetra p = 0 := by
      have z (i : Nat) (hi : i < 4) : m.get (p+i.toUInt64) = 0 := by
        apply fresh <;> simp [UInt64.toNat_add, Nat.toUInt64, poolBase] at b ⊢ <;> omega
      change decodeBE [m.get p, m.get (p+1), m.get (p+1+1), m.get (p+1+1+1)] = 0
      rw [UInt64.add_assoc, UInt64.add_assoc, show (1+1 : UInt64) = 2 by decide,
        show (2+1 : UInt64) = 3 by decide, show m.get p = 0 from fresh p (by omega) (by omega),
        show m.get (p+1) = 0 from z 1 (by decide), show m.get (p+2) = 0 from z 2 (by decide),
        show m.get (p+3) = 0 from z 3 (by decide)]
      rfl
    have step := ih (m.writeBE .tetra p t.toUInt64) (p+4) (by omega) (by omega)
      (fun q lo hi => (keep _ _ b (by omega)).trans (fresh q (by omega) (by omega)))
    obtain ⟨q, eq⟩ := step
    refine ⟨q, ?_⟩
    have a := Sem.alignAddr_of_aligned .tetra p ha
    have a' := Sem.alignAddr_of_aligned .tetra (p+4) (by change (p+4).toNat % 4 = 0; omega)
    rw [List.map_cons, List.cons_append, writeTetras, ← eq, dataRecord]
    split <;> simp only [resolve, patch, a, a', empty, Bool.false_eq_true, ↓reduceIte]

private theorem resolve_segments (img : CanonicalImage) (ss : List Segment)
    (wf : ∀ s ∈ ss, s.WF) (disj : ss.Pairwise fun s t => ∀ p, s.contains p → ¬t.contains p)
    (m : Mem) (p : UInt64) (fresh : ∀ s ∈ ss, ∀ q, s.contains q → m.get q = 0) :
    resolve m p false (ss.flatMap Segment.records ++ trailer img) =
      .ok ⟨ss.foldl Segment.write m, img.rG, img.hG_lo, img.globals, img.size_globals⟩ := by
  induction ss generalizing m p with
  | nil =>
    have g : img.rG.val.toUInt8.toNat = img.rG.val := Nat.mod_eq_of_lt img.rG.isLt
    have valid : ¬(img.rG.val.toUInt8.toNat < 32 ∨
        img.rG.val.toUInt8.toNat + img.postGlobals.size ≠ 256) := by
      rw [g, img.hPost]
      have := img.hG_lo
      omega
    simp only [List.flatMap_nil, List.nil_append, trailer, resolve, dite_eq_right valid]
    simp only [g]
    rfl
  | cons s ss ih =>
    obtain ⟨d, ds⟩ := List.pairwise_cons.mp disj
    have h := wf s (by simp)
    obtain ⟨q, e⟩ := resolve_words s.words (ss.flatMap Segment.records ++ trailer img) m s.base
      h.1 h.2 (fun p l u => fresh s (by simp) p ⟨l,u⟩)
    rw [List.flatMap_cons, Segment.records, List.cons_append, List.cons_append, List.append_assoc,
      resolve, e]
    apply ih (fun t ht => wf t (by simp [ht])) ds
    intro t ht r hr
    exact (outside s h m (fun hs => d t ht r hs hr)).trans (fresh t (by simp [ht]) r hr)

theorem resolve_canonical_eq (img : CanonicalImage) (h : CanonicalImageWF img) :
    resolveObject (canonicalObject img) =
      .ok ⟨img.toMem, img.rG, img.hG_lo, img.globals, img.size_globals⟩ :=
  resolve_segments img img.segments h.layout h.disjoint .empty 0 (fun _ _ _ _ => rfl)

theorem resolve_canonical (img : CanonicalImage) (h : CanonicalImageWF img) :
    ∃ res, resolveObject (canonicalObject img) = .ok res ∧
      res.rG = img.rG ∧ res.globals = img.globals ∧ Mem.Equiv res.mem img.toMem :=
  ⟨_, resolve_canonical_eq img h, rfl, rfl, fun _ => rfl⟩

end MMIXWare

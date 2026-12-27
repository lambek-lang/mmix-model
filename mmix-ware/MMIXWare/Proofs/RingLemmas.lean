import MMIXWare.Proofs.Storage

namespace MMIXWare
open MMIX ISA ArchRegs

variable {a b : ArchRegs} {r : Ring} {m : Mem} {d l : Nat} {t : List UInt64}

theorem Window.reindex {limit : Nat} (h : Window a d l limit t r m) (hg : b.rG = a.rG)
    (hv : b.globals = a.globals) : Window b d l limit t r m :=
  ⟨⟨by rw [hg]; exact h.globals.rg, by rw [hg, hv]; exact h.globals.agree⟩, h.rl, h.ptr, h.live⟩

theorem ring_readReg_eq (h : RingRefines a r m) (x : Reg) :
    a.readReg x = r.readReg x := by
  rw [ArchRegs.readReg, Ring.readReg]
  simp only [h.globals.rg, h.rl]
  split
  · exact h.globals.agree _ ‹_› x.idx.toNat_lt
  · split
    · rename_i hi
      have := a.hCap
      obtain ⟨s, hs, _, c⟩ := h.live
      rw [addr_eq h.ptr (Nat.le_of_lt a.hDepth), addr_add, slot_addr (by omega),
        c.ring _ (by omega) (by omega), flatten, List.getElem?_append_right]
      · simp
      · simp
    · rw [List.getElem?_eq_none (by omega)]
      rfl

theorem ring_putGlobal_refines (h : RingRefines a r m) {i : Nat} (hi : i < 256) (v : UInt64) :
    RingRefines (a.putGlobal i v)
      { r with globals := r.globals.setIfInBounds i v, hGlob := by simp [r.hGlob] } m := by
  obtain ⟨s, hs, occ, c⟩ := h.live
  refine ⟨⟨h.globals.rg, ?_⟩, h.rl, h.ptr, s, hs, occ, c.transport rfl rfl⟩
  intro k hk ku
  simp only [putGlobal, getD_set _ _ (show i < a.globals.size by rwa [a.hGlob]),
    getD_set _ _ (show i < r.globals.size by rwa [r.hGlob]), h.globals.agree k hk ku]

private theorem put_local (h : RingRefines a r m) {i : Nat} (hi : i < a.locals.length) (v : UInt64) :
    Window a (savedDepth a.stack) a.locals.length (savedDepth a.stack)
      (flattenSaved a.stack ++ a.locals.set i v) (r.putLocal (r.rO + 8*i.toUInt64) v) m := by
  obtain ⟨s, hs, occ, c⟩ := h.live
  refine ⟨⟨h.globals.rg, h.globals.agree⟩, h.rl, h.ptr, s, hs, occ, ?_⟩
  have := a.hCap
  rw [addr_eq h.ptr (Nat.le_of_lt a.hDepth), addr_add]
  apply c.put (by omega) (by omega) (by omega) (Nat.le_of_lt occ)
  · rw [List.getElem?_append_right (by simp)]
    simp [hi]
  · intro j hj ne
    refine ⟨hj, ?_⟩
    unfold flatten
    by_cases small : j < (flattenSaved a.stack).length
    · rw [List.getElem?_append_left small, List.getElem?_append_left small]
    · rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by omega),
        List.getElem?_set, ite_eq_right]
      rw [length_flattenSaved] at *
      omega

theorem ring_writeReg_refines (h : RingRefines a r m) {x : Reg} {v : UInt64}
    (ok : a.writeReg x v = .ok b) : RingRefines b (r.writeReg x v) m := by
  unfold ArchRegs.writeReg at ok
  rw [Ring.writeReg, h.globals.rg]
  split at ok
  · rename_i hg
    cases ok
    rw [ite_eq_left hg]
    simpa only [h.globals.rg] using ring_putGlobal_refines h x.idx.toNat_lt v
  · rename_i hg
    rw [ite_eq_right hg]
    split at ok
    · rename_i hl
      cases ok
      simp only [RingRefines, flatten, List.length_set]
      rw [show x.idx.toUInt64 = x.idx.toNat.toUInt64 by apply UInt64.toNat_inj.mp; simp [Nat.toUInt64]]
      exact (put_local h hl v).reindex rfl rfl
    · contradiction

/-- The extra slot on global PUSH permits s to advance past the old d.
For ordinary allocation the bound on l keeps s at or below d. -/
theorem ring_grow_refines (h : Window a d l d t r m) (len : t.length = d+l)
    (cap : d+l+1 ≤ stackCapOctas) {limit : Nat} (lo : d ≤ limit)
    (fit : d+l+1 < limit + lringSize) (v : UInt64) :
    Window a d (l+1) limit (t ++ [v]) (r.grow m v).1 (r.grow m v).2 ∧
    UserEq m (r.grow m v).2 := by
  obtain ⟨s, hs, occ, c⟩ := h.live
  let q := { r.putLocal (addr (d+l)) v with rL := l+1 }
  have cq : Cells (t ++ [v]) s (d+l+1) q m := by
    refine Cells.transport (r := r.putLocal (addr (d+l)) v) ?_ rfl rfl
    apply c.put (by omega) (by omega) (by omega) (by omega)
    · rw [← len, List.getElem?_concat_length]
    · intro i hi ne
      exact ⟨by omega, (List.getElem?_append_left (by omega)).symm⟩
  have eq : r.grow m v =
      if (d+l+1)%lringSize = s%lringSize then q.spill m else (q,m) := by
    simp only [q, Ring.grow, Ring.putLocal, h.rl, addr_eq h.ptr (by omega), addr_add, addr_next,
      addr_eq c.ptr (by omega), slot_addr (show d+l+1 ≤ stackCapOctas from cap),
      slot_addr (show s ≤ stackCapOctas by omega)]
  rw [eq]
  split
  · obtain ⟨cs, hm⟩ := ring_spill_preserves cq (by omega) cap
    refine ⟨⟨⟨h.globals.rg, h.globals.agree⟩, rfl, h.ptr, s+1, ?_, by omega, cs⟩, hm⟩
    unfold lringSize at *
    omega
  · refine ⟨⟨⟨h.globals.rg, h.globals.agree⟩, rfl, h.ptr, s, by omega, ?_, cq⟩, .refl _⟩
    unfold lringSize at *
    omega

private theorem growMany_refines (h : Window a d l d t r m) (len : t.length = d+l)
    (k : Nat) (cap : d+l+k ≤ stackCapOctas) (fit : l+k < lringSize) :
    Window a d (l+k) d (t ++ List.replicate k 0) (r.growMany m k).1 (r.growMany m k).2 ∧
    UserEq m (r.growMany m k).2 := by
  induction k generalizing r m l t with
  | zero => simpa [Ring.growMany] using And.intro h (UserEq.refl m)
  | succ k ih =>
    obtain ⟨g, u⟩ := ring_grow_refines h len (by omega) (Nat.le_refl _) (by omega) 0
    obtain ⟨g', u'⟩ := ih g (by simp [len, Nat.add_assoc]) (by omega) (by omega)
    rw [Ring.growMany, List.replicate_succ, show l+k.succ = l+1+k by omega]
    simp only [List.append_assoc, List.cons_append, List.nil_append] at g'
    exact ⟨g', u.trans u'⟩

theorem ring_ensureDest_refines (h : RingRefines a r m) {x : Reg}
    (ok : a.ensureDest x = .ok b) :
    RingRefines b (r.ensureDest m x).1 (r.ensureDest m x).2 ∧ UserEq m (r.ensureDest m x).2 := by
  simp only [ArchRegs.ensureDest] at ok
  simp only [Ring.ensureDest, h.globals.rg, h.rl]
  split at ok
  · rename_i hg
    cases ok
    rw [ite_eq_left hg]
    exact ⟨h, .refl _⟩
  · rename_i hg
    rw [ite_eq_right hg]
    split at ok
    · rename_i cap
      cases ok
      have := a.hL_le
      have := a.rG.isLt
      have g := growMany_refines h (length_flatten a) (x.idx.toNat+1-a.locals.length)
        (by omega) (by unfold lringSize; omega)
      simp only [RingRefines, flatten, List.length_append, List.length_replicate]
      refine ⟨?_, g.2⟩
      rw [← List.append_assoc]
      exact g.1.reindex rfl rfl
    · contradiction

private theorem shift {lim k : Nat} (h : Window a d l lim t r m) (hk : k ≤ l)
    (hs : lim ≤ d+k) (cap : d+k ≤ stackCapOctas) :
    Window a (d+k) (l-k) (d+k) t {r with rO := r.rO + 8*k.toUInt64, rL := r.rL - k} m := by
  obtain ⟨s, le, occ, c⟩ := h.live
  refine ⟨⟨h.globals.rg, h.globals.agree⟩, congrArg (· - k) h.rl,
    ?_, s, by omega, by omega, ?_⟩
  · change (r.rO + 8*k.toUInt64).toNat = _
    rw [addr_eq h.ptr (by omega), addr_add, addr_nat cap]
  · rw [show d+k+(l-k) = d+l by omega]
    exact c.transport rfl rfl

theorem ring_pushWindow_refines (h : RingRefines a r m) {x : Reg}
    (ok : a.pushWindow x = .ok b) :
    RingRefines b (r.pushWindow m x).1 (r.pushWindow m x).2 ∧ UserEq m (r.pushWindow m x).2 := by
  simp only [ArchRegs.pushWindow] at ok
  split at ok
  · contradiction
  rename_i allocated
  split at ok <;> rename_i hg <;> split at ok <;> try contradiction
  all_goals
    rename_i cap
    cases ok
    simp only [Ring.pushWindow, h.globals.rg, h.rl, hg, ↓reduceIte, RingRefines, savedDepth, flatten,
      flattenSaved, List.length_take, List.length_drop] at cap ⊢
  · simp only [Nat.min_self, List.take_of_length_le (Nat.le_refl _),
      List.drop_eq_nil_of_le (Nat.le_succ _)] at cap ⊢
    obtain ⟨g, u⟩ := ring_grow_refines h (length_flatten a) (Nat.le_of_lt cap.1)
      (Nat.le_add_right _ (a.locals.length+1)) (by unfold lringSize; omega) a.locals.length.toUInt64
    have sh := shift g (Nat.le_refl _) (Nat.le_refl _) (by omega)
    refine ⟨?_, u⟩
    simp only [List.append_nil, Nat.sub_eq_zero_of_le (Nat.le_succ _), Nat.add_assoc]
    rw [Nat.sub_self] at sh
    exact sh.reindex rfl rfl
  · have hl : x.idx.toNat < a.locals.length := by omega
    simp only [Nat.min_eq_left (Nat.le_of_lt hl)] at cap ⊢
    have sh := shift (put_local h hl x.idx.toNat.toUInt64) (k := x.idx.toNat+1)
      hl (by omega) (by omega)
    rw [List.set_eq_take_append_cons_drop, ite_eq_left hl] at sh
    simp only [Nat.add_assoc, List.append_assoc, List.cons_append, List.nil_append] at sh ⊢
    exact ⟨sh.reindex rfl rfl, .refl _⟩

theorem ring_shrinkRL_refines (h : RingRefines a r m) (v : UInt64) :
    RingRefines (a.shrinkRL v) (r.shrinkRL v) m := by
  obtain ⟨s, hs, occ, c⟩ := h.live
  simp only [RingRefines, ArchRegs.shrinkRL, Ring.shrinkRL, List.length_take]
  refine ⟨⟨h.globals.rg, h.globals.agree⟩, by rw [h.rl, Nat.min_comm],
    h.ptr, s, hs, by omega, ?_⟩
  refine Cells.transport (r := r) ?_ rfl rfl
  apply c.restrict (by omega)
  intro i hi
  simp only [flatten]
  by_cases small : i < (flattenSaved a.stack).length
  · rw [List.getElem?_append_left small, List.getElem?_append_left small]
  · rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by omega),
      List.getElem?_take_of_lt]
    rw [length_flattenSaved] at small ⊢
    omega

theorem ring_setRG_refines (h : RingRefines a r m) (v : UInt64) :
    Option.Rel (fun a' r' => RingRefines a' r' m) (a.setRG v) (r.setRG v) := by
  simp only [ArchRegs.setRG, Ring.setRG, h.rl, h.globals.rg]
  split
  · obtain ⟨s, hs, occ, c⟩ := h.live
    refine .some ⟨⟨rfl, ?_⟩, rfl, h.ptr, s, hs, occ, c.transport rfl rfl⟩
    intro k lo hi
    rw [exposeGlobals_get _ _ _ _ a.hGlob lo hi,
        exposeGlobals_get _ _ _ _ r.hGlob lo hi]
    split
    · rfl
    · exact h.globals.agree _ (by omega) hi
  · exact .none

private theorem pop_principal (h : RingRefines a r m) (x : UInt8) :
    (if x.toNat > 0 ∧ x.toNat ≤ r.rL then r.readReg ⟨x-1⟩ else 0) =
      principal a.locals x.toNat := by
  simp only [principal, h.rl]
  split
  · have := a.hL_le
    rw [← ring_readReg_eq h, ArchRegs.readReg]
    have pos : (1 : UInt8) ≤ x := by
      rw [UInt8.le_iff_toNat_le]
      exact ‹x.toNat > 0 ∧ _›.1
    simp only [UInt8.toNat_sub_of_le x 1 pos, show (1 : UInt8).toNat = 1 by rfl]
    rw [ite_eq_right (by omega)]
  · rfl

/-- Recover the hole before truncation, including the case s = D where
even the hole is on the backing store. -/
private theorem reveal {s j top : Nat} (c : Cells t s top r m) (le : s ≤ j+1)
    (ptr : r.rO.toNat = stackBase.toNat + 8*(j+1)) (cap : j+1 ≤ stackCapOctas)
    (occ : top-s < lringSize) :
    let q := if r.rS = r.rO then r.unspill m else r
    Cells t (min s j) top q m ∧ q.rO = addr (j+1) ∧ q.rL = r.rL ∧
      q.rG = r.rG ∧ q.globals = r.globals := by
  have po := addr_eq ptr cap
  split
  · rename_i e
    have := c.ptr
    rw [e] at this
    have eq : s = j+1 := by omega
    subst s
    rw [Nat.min_eq_right (Nat.le_succ _)]
    exact ⟨c.unspill cap (by omega), po, rfl, rfl, rfl⟩
  · rename_i e
    have hs : s ≤ j := by
      apply Nat.le_of_not_gt
      intro ng
      have eq : s = j+1 := by omega
      exact e (UInt64.toNat_inj.mp (by rw [c.ptr, ptr, eq]))
    rw [Nat.min_eq_left hs]
    exact ⟨c, po, rfl, rfl, rfl⟩

private theorem restore_count {s j : Nat} (c : Cells t s l r m) (le : s ≤ j)
    (ptr : r.rO = addr (j+1)) (cap : j+1 ≤ stackCapOctas) (hj : d ≤ j) :
    j-d+1 - ((r.rO-r.rS).toNat / 8) = s-d := by
  rw [UInt64.toNat_sub_of_le, ptr, addr_nat cap, c.ptr]
  · omega
  · rw [UInt64.le_iff_toNat_le, ptr, addr_nat cap, c.ptr]
    omega

private theorem restored_at (fs : List SavedFrame) (f : SavedFrame) (v : List UInt64)
    (g n i : Nat) (hi : i < savedDepth fs + (restored f v g n).length) :
    (flattenSaved fs ++ restored f v g n)[i]? =
      if savedDepth fs + f.saved.length = i then some (principal v n)
      else (flattenSaved (f :: fs) ++ v)[i]? := by
  rw [length_restored] at hi
  simp only [restored, flattenSaved, List.append_assoc, List.cons_append, List.nil_append]
  by_cases a : i < savedDepth fs
  · rw [ite_eq_right (by omega), List.getElem?_append_left (by simpa),
        List.getElem?_append_left (by simpa)]
  have le : (flattenSaved fs).length ≤ i := by simp; omega
  rw [List.getElem?_append_right le, List.getElem?_append_right le, length_flattenSaved,
    List.getElem?_take_of_lt (by omega)]
  by_cases b : i < savedDepth fs + f.saved.length
  · have lt : i - savedDepth fs < f.saved.length := by omega
    rw [ite_eq_right (by omega), List.getElem?_append_left lt, List.getElem?_append_left lt]
  have ge : f.saved.length ≤ i - savedDepth fs := by omega
  rw [List.getElem?_append_right ge, List.getElem?_append_right ge, returns, ite_eq_right (by omega)]
  split
  · rw [show i - savedDepth fs - f.saved.length = 0 by omega]
    rfl
  · let k := i - savedDepth fs - f.saved.length - 1
    rw [show i - savedDepth fs - f.saved.length = k+1 by unfold k; omega]
    simp only [List.getElem?_cons_succ]
    exact List.getElem?_take_of_lt (by unfold k; omega)

private theorem hole_value (fs : List SavedFrame) (f : SavedFrame) (v : List UInt64) :
    ((flattenSaved (f :: fs) ++ v)[savedDepth fs + f.saved.length]?.getD 0).toUInt8.toNat =
      f.saved.length := by
  have len : (flattenSaved fs ++ f.saved).length = savedDepth fs + f.saved.length := by simp
  rw [flattenSaved, List.append_assoc, List.getElem?_append_right (Nat.le_of_eq len), len, Nat.sub_self]
  have := f.fits
  simp [Nat.toUInt64]
  omega

private theorem rebuild (fs : List SavedFrame) (f : SavedFrame) (v : List UInt64) (g n : Nat)
    {s : Nat} (hs : s ≤ savedDepth fs) (cap : savedDepth fs + f.saved.length ≤ stackCapOctas)
    (occ : savedDepth fs + (restored f v g n).length - s < lringSize)
    (c : Cells (flattenSaved (f :: fs) ++ v) s
      (savedDepth fs + (restored f v g n).length) r m) :
    Cells (flattenSaved fs ++ restored f v g n) s (savedDepth fs + (restored f v g n).length)
      (if f.saved.length < (restored f v g n).length then
        r.putLocal (addr (savedDepth fs + f.saved.length)) (principal v n) else r) m := by
  split
  · apply c.put (by omega) (by omega) cap (Nat.le_of_lt occ)
    · rw [restored_at _ _ _ _ _ _ (by omega), ite_eq_left rfl]
    · intro i hi ne
      exact ⟨hi, by rw [restored_at _ _ _ _ _ _ hi, ite_eq_right ne]⟩
  · apply c.restrict (Nat.le_refl _)
    intro i hi
    rw [restored_at _ _ _ _ _ _ hi, ite_eq_right (by omega)]

theorem ring_popWindow_refines (h : RingRefines a r m) {x : UInt8}
    (ok : a.popWindow x = .ok b) : RingRefines b (r.popWindow m x) m := by
  obtain ⟨s, hs, occ, c⟩ := h.live
  have ptr := h.ptr
  have dep := a.hDepth
  unfold ArchRegs.popWindow at ok
  split at ok
  · contradiction
  rename_i f fs st
  cases ok
  simp only [flatten, st, savedDepth] at c hs occ ptr dep
  let d := savedDepth fs
  let j := d + f.saved.length
  let v := restored f a.locals a.rG.val x.toNat
  have bound : d + v.length ≤ j+1 + a.locals.length := pop_footprint f fs _ _ _
  have fit : d + v.length - min s d < lringSize := by
    have le : v.length ≤ a.rG.val := by
      unfold v
      rw [length_restored]
      exact Nat.min_le_left ..
    have := a.rG.isLt
    unfold lringSize at *
    unfold j d at *
    omega
  obtain ⟨cq, qo, ql, qg, qv⟩ := reveal c hs ptr (Nat.le_of_lt dep) occ
  let q := if r.rS = r.rO then r.unspill m else r
  have hole : q.rO - 8 = addr j := by rw [show q.rO = addr (j+1) from qo,
    ← addr_next, UInt64.add_sub_cancel]
  have hj : j+1 < stackCapOctas := dep
  have hval : (q.lring.getD (Ring.slot (addr j)) 0).toUInt8.toNat = f.saved.length := by
    rw [slot_addr (by omega)]
    have get := cq.ring j (Nat.min_le_right ..) (by unfold j d; omega)
    exact (congrArg (fun z : UInt64 => z.toUInt8.toNat) get).trans (hole_value fs f a.locals)
  have count : f.saved.length+1 - ((q.rO-q.rS).toNat / 8) = min s j - d := by
    have eq := restore_count (d := d) cq (Nat.min_le_right ..) qo (Nat.le_of_lt dep)
      (Nat.le_add_right ..)
    simpa [j, d] using eq
  have frontier : min s j - (min s j - d) = min s d := by unfold j; omega
  have live := cq.restrict (u := flattenSaved (f :: fs) ++ a.locals) bound (fun _ _ => rfl)
  obtain ⟨cr, _, rl, rg, rv⟩ := live.restore (min s j - d) (by omega) (by omega)
    (by rw [frontier]; omega)
  change Cells _ (min s j - (min s j - d)) _ _ _ at cr
  rw [frontier] at cr
  let z := q.restore m (min s j - d)
  have zl : z.rL = a.locals.length := rl.trans (ql.trans h.rl)
  have zg : z.rG = a.rG.val := rg.trans (qg.trans h.globals.rg)
  have zv : z.globals = r.globals := rv.trans qv
  have final := rebuild fs f a.locals a.rG.val x.toNat (Nat.min_le_right s d)
    (Nat.le_of_lt (Nat.lt_of_succ_lt hj)) fit cr
  have back : addr j - 8*f.saved.length.toUInt64 = addr d := by
    unfold j
    rw [← addr_add, UInt64.add_sub_cancel]
  have vl : min z.rG (f.saved.length + min x.toNat (z.rL+1)) = v.length := by
    rw [zg, zl]; exact (length_restored ..).symm
  dsimp only [z, q] at hole hval count vl
  simp only [Ring.popWindow, pop_principal h, hole, hval, count, vl, back, RingRefines, flatten]
  refine ⟨?_, rfl, addr_nat (show d ≤ stackCapOctas by unfold j at hj; omega),
    min s d, Nat.min_le_right .., fit, final.transport rfl rfl⟩
  have g : Globals a z := by
    refine ⟨zg, ?_⟩
    rw [zv]
    exact h.globals.agree
  split <;> exact ⟨g.rg, g.agree⟩

end MMIXWare

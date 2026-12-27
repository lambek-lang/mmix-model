import MMIXWare.Proofs.RingLemmas

namespace MMIXWare
open MMIX ISA

/-- Agreement on the first n octas of Stack_Segment. -/
def StackEq (n : Nat) (m' m : Mem) : Prop :=
  ∀ i, i < n → m'.readBE .octa (addr i) = m.readBE .octa (addr i)

namespace Context
variable {m m' : Mem} {r : Ring} {a : ArchRegs} {d n s : Nat}

/-- Peel a serialized cell, retaining agreement below it. -/
private theorem peel {v : UInt64} (cap : n < stackCapOctas)
    (eq : StackEq (n+1) m' (m.writeBE .octa (addr n) v)) :
    m'.readBE .octa (addr n) = v ∧ StackEq n m' m := by
  constructor
  · rw [eq n (by omega), Mem.readBE_writeBE, zeroExtend_octa]
  intro i hi
  rw [eq i (by omega), Mem.writeBE_preserves_disjoint]
  intro j hj k hk e
  have := congrArg UInt64.toNat e
  rw [octa_byte (by omega) hj, octa_byte (by omega) hk] at this
  change j < 8 at hj
  change k < 8 at hk
  omega

private theorem flush {t : List UInt64} (c : Cells t s n r m) (k : Nat)
    (count : s+k = n) (cap : n ≤ stackCapOctas) :
    let p := r.flushRing m k
    Cells t n n p.1 p.2 ∧ p.1.rG = r.rG ∧ p.1.globals = r.globals := by
  induction k generalizing s r m with
  | zero => rw [Nat.add_zero] at count; subst s; exact ⟨c, rfl, rfl⟩
  | succ k ih =>
    rw [Ring.flushRing]
    exact ih (ring_spill_preserves c (by omega) cap).1 (by omega)

private theorem flushWindow {t : List UInt64} {l : Nat}
    (h : Window a d l (d+l) t r m) (cap : d+l ≤ stackCapOctas) :
    let p := r.flushRing m ((addr (d+l)-r.rS).toNat / 8)
    Cells t (d+l) (d+l) p.1 p.2 ∧ Globals a p.1 := by
  obtain ⟨s, hs, _, c⟩ := h.live
  have count : s + (addr (d+l)-r.rS).toNat / 8 = d+l := by
    rw [UInt64.toNat_sub_of_le, addr_nat cap, c.ptr]
    · omega
    · rw [UInt64.le_iff_toNat_le, addr_nat cap, c.ptr]; omega
  obtain ⟨cs, rg, gl⟩ := flush c _ count cap
  exact ⟨cs, rg.trans h.globals.rg, by rw [gl]; exact h.globals.agree⟩

private theorem globals (h : Globals a r) (initial : Array UInt64) (size : initial.size = 256)
    (bound : r.rG + n ≤ 256) (cap : d+n ≤ stackCapOctas)
    (eq : StackEq (d+n) m' ((List.range n).foldl (fun u i =>
      u.writeBE .octa (addr d+8*i.toUInt64) (r.globals.getD (r.rG+i) 0)) m)) :
    let xs := (List.range n).foldl (fun xs i =>
      xs.setIfInBounds (r.rG+i) (m'.readBE .octa (addr d+8*i.toUInt64))) initial
    StackEq d m' m ∧ xs.size = 256 ∧
    ∀ k, r.rG ≤ k → k < r.rG+n → a.globals.getD k 0 = xs.getD k 0 := by
  induction n with
  | zero => exact ⟨eq, size, fun k lo hi => by omega⟩
  | succ n ih =>
    simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
      ← Nat.add_assoc] at eq ⊢
    rw [addr_add] at eq
    obtain ⟨last, tail⟩ := peel (by omega) eq
    obtain ⟨mem, sz, agree⟩ := ih (by omega) (by omega) tail
    rw [addr_add, last]
    refine ⟨mem, by simp only [Array.size_setIfInBounds, sz], fun k lo hi => ?_⟩
    rw [getD_set _ _ (by omega)]
    split
    · subst k; exact h.agree _ (by rw [← h.rg]; omega) (by omega)
    · exact agree k lo (by omega)

private theorem specials (ks : List OrdSpecial) (sp init : OrdSpecials)
    (cap : d+ks.length ≤ stackCapOctas) :
    let p := ks.foldl (fun (u, a) k => (u.writeBE .octa a (sp.get k), a+8)) (m, addr d)
    p.2 = addr (d+ks.length) ∧
    ∀ m', StackEq (d+ks.length) m' p.1 → StackEq d m' m ∧
      ∃ out : OrdSpecials, ks.reverse.foldl (fun (u, a) k =>
        (u.set k (m'.readBE .octa (a-8)), a-8)) (init, addr (d+ks.length)) = (out, addr d) ∧
        ∀ k ∈ ks, out.get k = sp.get k := by
  induction ks generalizing d m with
  | nil => exact ⟨rfl, fun _ eq => ⟨eq, init, rfl, by simp⟩⟩
  | cons k ks ih =>
    rw [List.length_cons] at cap
    obtain ⟨top, undo⟩ := ih (m := m.writeBE .octa (addr d) (sp.get k)) (d := d+1) (by omega)
    simp only [List.foldl_cons, List.length_cons, addr_next, List.reverse_cons, List.foldl_append,
      show d+(ks.length+1) = d+1+ks.length by omega]
    refine ⟨top, fun m' eq => ?_⟩
    obtain ⟨e, out, read, agree⟩ := undo m' eq
    obtain ⟨last, tail⟩ := peel (by omega) e
    rw [read, List.foldl_nil]
    simp only [← addr_next, UInt64.add_sub_cancel, last]
    refine ⟨tail, out.set k (sp.get k), rfl, ?_⟩
    intro j hj
    rw [OrdSpecials.get_set]
    split
    · subst j; rfl
    · exact agree j ((List.mem_cons.mp hj).resolve_left (Ne.symm ‹k ≠ j›))

private theorem hole_byte (old : UInt64) (l : Nat) (hl : l < 256) :
    (old - old.toUInt32.toUInt64 + l.toUInt64).toUInt8.toNat = l := by
  change (old - old.toUInt32.toUInt64 + l.toUInt64).toNat % 256 = l
  rw [UInt64.toNat_add, UInt64.toNat_sub]
  simp [Nat.toUInt64]
  omega

private theorem unpackG (g : Nat) (lo : 32 ≤ g) (hi : g < 256) (ra : Arith.WareStatus) :
    max 32 ((g.toUInt64 * 2^56 + ra.toUInt64).toNat / 2^56) = g := by
  have := ra.toUInt64_lt
  rw [show (2^56 : UInt64) = 72057594037927936 by decide]
  simp [Nat.toUInt64, UInt64.toNat_mul, UInt64.toNat_add]
  omega

/-- UNSAVE unspills exactly the count and the live locals. All older
frames remain spilled, so the new frontier is the original depth. -/
private theorem restoreWindow {hole : UInt64}
    (len : n = savedDepth a.stack + a.locals.length)
    (c : Cells (a.flatten ++ [hole]) (n+1) (n+1) r m)
    (g : Globals a r) (cap : n+1 ≤ stackCapOctas)
    (byte : hole.toUInt8.toNat = a.locals.length) :
    let u := r.unspill m
    let l := (u.lring.getD (Ring.slot u.rS) 0).toUInt8.toNat
    let v := u.restore m l
    RingRefines a {v with rO := v.rS, rL := min l r.rG} m := by
  have cu := c.unspill cap (by unfold lringSize; omega)
  have size := a.hL_le
  have lt := a.rG.isLt
  have length : a.flatten.length = n := by simp [len]
  have count : ((r.unspill m).lring.getD (Ring.slot (r.unspill m).rS) 0).toUInt8.toNat =
      a.locals.length := by
    rw [addr_eq cu.ptr (by omega), slot_addr (by omega), cu.ring n (by omega) (by omega),
      ← length, List.getElem?_concat_length]
    exact byte
  have live := cu.restrict (k := n) (u := a.flatten) (by omega)
    (fun i hi => List.getElem?_append_left (by omega))
  obtain ⟨cv, _, _, rg, glob⟩ := live.restore a.locals.length (by omega) (by omega)
    (by unfold lringSize; omega)
  rw [show n - a.locals.length = savedDepth a.stack by omega, len] at cv
  dsimp only
  rw [count, Nat.min_eq_left (by rw [g.rg]; exact size)]
  refine ⟨⟨rg.trans g.rg, ?_⟩, rfl, cv.ptr, savedDepth a.stack, Nat.le_refl _,
    by unfold lringSize; omega, cv.transport rfl rfl⟩
  dsimp only; rw [glob]; exact g.agree

/-- First free octa after the count, globals, twelve specials and packed G/A. -/
def extent (a : ArchRegs) : Nat :=
  savedDepth a.stack + a.locals.length + 1 + (256-a.rG.val) + Ring.saved.length + 1

def Restored (a : ArchRegs) (sp : OrdSpecials) (ra : Arith.WareStatus) (m : Mem)
    (result : Ring × OrdSpecials × Arith.WareStatus) : Prop :=
  RingRefines a result.1 m ∧
  (∀ k ∈ Ring.saved, result.2.1.get k = sp.get k) ∧ result.2.2 = ra

private theorem tail {hole : UInt64} {ra : Arith.WareStatus} {x : Reg} (sp init : OrdSpecials)
    (dest : r.rG ≤ x.idx.toNat)
    (len : n = savedDepth a.stack + a.locals.length)
    (c : Cells (a.flatten ++ [hole]) (n+1) (n+1) r m)
    (g : Globals a r) (cap : extent a ≤ stackCapOctas)
    (byte : hole.toUInt8.toNat = a.locals.length) :
    let p := r.saveTail m (addr (n+1)) sp ra x
    ∀ (t : Ring) (m' : Mem),
      StackEq (extent a) m' p.2 →
      Restored a sp ra m' (t.unsaveCtx m' init (p.1.readReg x)) := by
  let d := n+1
  let b := d+(256-r.rG)
  let top := b+Ring.saved.length
  have ext : extent a = top+1 := by unfold extent top b d; rw [len, g.rg]
  rw [ext] at cap
  have bg : b ≤ top := Nat.le_add_right ..
  have db : d ≤ b := Nat.le_add_right ..
  have nd : d = n+1 := rfl
  have lo : 32 ≤ r.rG := g.rg.symm ▸ a.hG_lo
  have hi : r.rG < 256 := g.rg.symm ▸ a.rG.isLt
  let mg := (List.range (256-r.rG)).foldl (fun (u : Mem) i =>
    u.writeBE .octa (addr d+8*i.toUInt64) (r.globals.getD (r.rG+i) 0)) m
  obtain ⟨pos, undo⟩ := specials (d := b) (m := mg) Ring.saved sp init (by omega)
  have read : (r.saveTail m (addr d) sp ra x).1.readReg x = addr top := by
    simp only [Ring.saveTail, Ring.writeReg, Ring.readReg, addr_add d (256-r.rG), ite_eq_left dest]
    rw [getD_set _ _ (by rw [r.hGlob]; exact x.idx.toNat_lt), ite_eq_left rfl]
    exact pos
  dsimp only
  intro t m' eq
  rw [ext] at eq
  simp only [Ring.saveTail, addr_add (n+1) (256-r.rG)] at eq
  rw [pos] at eq
  obtain ⟨ga, rest⟩ := peel (n := top) cap eq
  obtain ⟨geq, out, readSp, spok⟩ := undo m' rest
  obtain ⟨below, size, agree⟩ := globals (m := m) (d := d) (n := 256-r.rG)
    g t.globals t.hGlob (by omega) (by change b ≤ _; omega) geq
  let xs := (List.range (256-r.rG)).foldl (fun xs i =>
    xs.setIfInBounds (r.rG+i) (m'.readBE .octa (addr d+8*i.toUInt64))) t.globals
  let u := {t with globals := xs, hGlob := size, rG := r.rG, rS := addr d}
  have cg : Globals a u :=
    ⟨g.rg, fun k hk ku => agree k (by rw [g.rg]; exact hk) (by omega)⟩
  have cells : Cells (a.flatten ++ [hole]) (n+1) (n+1) u m' :=
    ⟨addr_nat (by omega), fun i hi ht => (below i hi).trans (c.mem i hi ht),
      fun i hi ht => by omega⟩
  have window := restoreWindow len cells cg (by omega) byte
  have aligned := Sem.alignAddr_of_aligned .octa (addr top) (by
    rw [addr_nat (by omega)]; simp [stackBase, Width.byteWidth])
  have rg := unpackG _ lo hi ra
  have back : addr b - 8*(256-r.rG).toUInt64 = addr d := by
    unfold b; rw [← addr_add, UInt64.add_sub_cancel]
  rw [read]
  simp only [Ring.unsaveCtx, aligned, ga, rg, Arith.WareStatus.ofUInt64Mod_add_high]
  rw [readSp]
  simp only [back, Ring.unsaveBody]
  exact ⟨window, spok, rfl⟩

theorem save_restore {x : Reg} {ra : Arith.WareStatus} (h : RingRefines a r m)
    (sp init : OrdSpecials) (dest : r.rG ≤ x.idx.toNat)
    (cap : extent a ≤ stackCapOctas) :
    let p := r.saveCtx m sp ra x
    ∀ (t : Ring) (m' : Mem),
      StackEq (extent a) m' p.2 →
      Restored a sp ra m' (t.unsaveCtx m' init (p.1.readReg x)) := by
  let d := savedDepth a.stack
  let l := a.locals.length
  have room : d+l+1 ≤ stackCapOctas := by unfold extent at cap; unfold d l; omega
  let old := r.lring.getD (Ring.slot (addr (d+l))) 0
  let hole := old - old.toUInt32.toUInt64 + l.toUInt64
  obtain ⟨grow, _⟩ := ring_grow_refines h (ArchRegs.length_flatten a) room
    (limit := d+(l+1)) (Nat.le_add_right ..) (by unfold lringSize; omega) hole
  obtain ⟨c, g⟩ := flushWindow grow room
  have lt : l < 256 := Nat.lt_of_le_of_lt a.hL_le a.rG.isLt
  have undo := tail (ra := ra) sp init (by rw [g.rg, ← h.globals.rg]; exact dest)
    rfl c g cap (hole_byte old l lt)
  simp only [Ring.saveCtx, h.rl, addr_eq h.ptr (Nat.le_of_lt a.hDepth), addr_add, addr_next]
  exact undo

end Context

/-- Only the backing stack and serialized frame need survive. In particular
the destination's old value was serialized before SAVE replaced it with top.
Context.save_restore also permits an unrelated receiving ring. -/
theorem unsave_save_restores_observable_context {a : ArchRegs} {r : Ring} {m : Mem}
    {x : Reg} {ra : Arith.WareStatus} (h : RingRefines a r m)
    (sp init : OrdSpecials) (dest : r.rG ≤ x.idx.toNat)
    (cap : Context.extent a ≤ stackCapOctas) :
    let p := r.saveCtx m sp ra x
    ∀ m', StackEq (Context.extent a) m' p.2 →
      let q := p.1.unsaveCtx m' init (p.1.readReg x)
      RingRefines a q.1 m' ∧ q.1.rG = r.rG ∧ q.1.rL = r.rL ∧ q.1.rO = r.rO ∧
      (∀ k, q.1.readReg k = r.readReg k) ∧
      (∀ k ∈ Ring.saved, q.2.1.get k = sp.get k) ∧ q.2.2 = ra := by
  intro p m' eq
  obtain ⟨u, specials, status⟩ := Context.save_restore (ra := ra) h sp init dest cap p.1 m' eq
  exact ⟨u, u.globals.rg.trans h.globals.rg.symm, u.rl.trans h.rl.symm,
    UInt64.toNat_inj.mp (u.ptr.trans h.ptr.symm),
    fun k => (ring_readReg_eq u k).symm.trans (ring_readReg_eq h k), specials, status⟩

end MMIXWare

import MMIXWare.Proofs.Invariant

namespace MMIXWare
open MMIX

variable {a : ArchRegs} {r r' : Ring} {m n : Mem} {t u : List UInt64}
  {s top d l j : Nat}

theorem UserEq.refl (m : Mem) : UserEq m m := fun _ _ => rfl

theorem UserEq.trans {o : Mem} (h : UserEq m n) (k : UserEq n o) : UserEq m o :=
  fun p hp => (h p hp).trans (k p hp)

theorem UserEq.readBytes (h : UserEq m n) (p : UInt64) (len : Nat)
    (b : p.toNat + len ≤ stackBase.toNat) : m.readBytes p len = n.readBytes p len := by
  induction len generalizing p with
  | zero => rfl
  | succ len ih =>
    rw [Mem.readBytes, Mem.readBytes, h p (by omega), ih]
    simp [UInt64.toNat_add, stackBase] at b ⊢
    omega

theorem UserEq.readBE (h : UserEq m n) (w : Width) (p : UInt64)
    (b : p.toNat + w.byteWidth ≤ stackBase.toNat) : m.readBE w p = n.readBE w p :=
  congrArg decodeBE (h.readBytes p _ b)

theorem UserEq.writeBytes (h : UserEq m n) (p : UInt64) (bs : List UInt8) :
    UserEq (m.writeBytes p bs) (n.writeBytes p bs) := by
  induction bs generalizing m n p with
  | nil => exact h
  | cons _ _ ih =>
    apply ih
    intro q hq
    rw [Mem.get_set, Mem.get_set, h q hq]

theorem addr_nat {i : Nat} (hi : i ≤ stackCapOctas) :
    (addr i).toNat = stackBase.toNat + 8*i := by
  unfold stackCapOctas at hi
  simp [addr, stackBase, Nat.toUInt64, UInt64.toNat_add, UInt64.toNat_mul]
  omega

theorem addr_eq {x : UInt64} {i : Nat} (hx : x.toNat = stackBase.toNat + 8*i)
    (hi : i ≤ stackCapOctas) : x = addr i :=
  UInt64.toNat_inj.mp (hx.trans (addr_nat hi).symm)

theorem addr_add (i j : Nat) : addr i + 8*j.toUInt64 = addr (i+j) := by
  simp only [addr, Nat.toUInt64, UInt64.ofNat_add, UInt64.mul_add, UInt64.add_assoc]

theorem addr_next (i : Nat) : addr i + 8 = addr (i+1) := by
  simpa using addr_add i 1

theorem slot_addr {i : Nat} (hi : i ≤ stackCapOctas) :
    Ring.slot (addr i) = i % lringSize := by
  rw [Ring.slot, addr_nat hi]
  simp [stackBase, lringSize]
  omega

theorem octa_byte {i k : Nat} (hi : i < stackCapOctas) (hk : k < Width.octa.byteWidth) :
    (addr i + UInt64.ofNat k).toNat = stackBase.toNat + 8*i + k := by
  rw [UInt64.toNat_add, addr_nat (Nat.le_of_lt hi), UInt64.toNat_ofNat']
  change k < 8 at hk
  unfold stackCapOctas at hi
  simp [stackBase]
  omega

theorem ring_user_writeBytes_preserves (h : RingRefines a r m) (p : UInt64) (bs : List UInt8)
    (b : p.toNat + bs.length ≤ stackBase.toNat) :
    RingRefines a r (m.writeBytes p bs) := by
  obtain ⟨s, hs, occ, c⟩ := h.live
  refine ⟨h.globals, h.rl, h.ptr, s, hs, occ, c.ptr, ?_, c.ring⟩
  intro i hi ht
  rw [← c.mem i hi ht]
  unfold Mem.readBE
  apply congrArg decodeBE
  have above := addr_nat (show i ≤ stackCapOctas by have := a.hDepth; omega)
  generalize he : Width.octa.byteWidth = len
  have limit : (addr i).toNat + len ≤ userLimit.toNat := by
    rw [← he, above]
    have := a.hDepth
    simp [stackCapOctas, stackBase, userLimit, Width.byteWidth] at this ⊢
    omega
  have low : stackBase.toNat ≤ (addr i).toNat := by omega
  clear he above
  generalize addr i = q at *
  induction len generalizing q with
  | zero => rfl
  | succ len ih =>
    rw [Mem.readBytes, Mem.readBytes, Mem.write_preserves_outside, ih]
    · simp [UInt64.toNat_add, userLimit] at limit ⊢
      omega
    · simp [UInt64.toNat_add, userLimit] at limit ⊢
      omega
    · intro k hk eq
      have := congrArg UInt64.toNat eq
      simp [UInt64.toNat_add, UInt64.toNat_ofNat', stackBase] at this b low
      omega

theorem ring_user_writeBE_preserves (h : RingRefines a r m) (w : Width) (p v : UInt64)
    (b : p.toNat + w.byteWidth ≤ stackBase.toNat) :
    RingRefines a r (m.writeBE w p v) :=
  ring_user_writeBytes_preserves h p (encodeBE w v) (by rwa [encodeBE_length])

theorem Cells.transport (c : Cells t s top r m) (hl : r'.lring = r.lring)
    (hs : r'.rS = r.rS) : Cells t s top r' m := by
  exact ⟨hs ▸ c.ptr, c.mem, fun i h b => by rw [hl]; exact c.ring i h b⟩

theorem Cells.restrict (c : Cells t s top r m) {k : Nat} (le : k ≤ top)
    (eq : ∀ i, i < k → t[i]? = u[i]?) : Cells u s k r m :=
  ⟨c.ptr, fun i h b => by rw [c.mem i h (by omega), eq i b],
    fun i h b => by rw [c.ring i h (by omega), eq i b]⟩

/-- A live interval of at most 256 octas maps injectively to ring slots. -/
theorem Cells.put (c : Cells t s top r m) {k : Nat} {v : UInt64}
    (hj : s ≤ j) (jk : j < k) (cap : j ≤ stackCapOctas) (occ : k-s ≤ lringSize)
    (atj : u[j]? = some v)
    (rest : ∀ i, i < k → j ≠ i → i < top ∧ t[i]? = u[i]?) :
    Cells u s k (r.putLocal (addr j) v) m := by
  refine ⟨c.ptr, ?_, ?_⟩
  · intro i hi b
    obtain ⟨lt, eq⟩ := rest i b (by omega)
    rw [c.mem i hi lt, eq]
  · intro i hi b
    simp only [Ring.putLocal, slot_addr cap]
    rw [getD_set _ _ (by rw [r.hLring]; exact Nat.mod_lt _ (by decide))]
    by_cases e : j = i
    · subst i
      simp [atj]
    · obtain ⟨lt, eq⟩ := rest i b e
      rw [ite_eq_right, c.ring i hi lt, eq]
      unfold lringSize at *
      omega

theorem ring_spill_preserves (c : Cells t s top r m) (hs : s < top) (cap : top ≤ stackCapOctas) :
    Cells t (s+1) top (r.spill m).1 (r.spill m).2 ∧ UserEq m (r.spill m).2 := by
  have ptr := addr_eq c.ptr (by omega)
  simp only [Ring.spill, ptr, addr_next, slot_addr (show s ≤ stackCapOctas by omega)]
  refine ⟨⟨addr_nat (by omega), ?_, fun i hi => c.ring i (by omega)⟩, ?_⟩
  · intro i hi b
    by_cases e : i = s
    · subst i
      rw [Mem.readBE_writeBE, zeroExtend_octa]
      exact c.ring s (Nat.le_refl _) hs
    · rw [Mem.writeBE_preserves_disjoint, c.mem i (by omega) b]
      intro k hk j hj eq
      have := congrArg UInt64.toNat eq
      rw [octa_byte (by omega) hk, octa_byte (by omega) hj] at this
      change k < 8 at hk
      omega
  · intro p hp
    symm
    apply Mem.write_preserves_outside
    rw [encodeBE_length]
    intro k hk e
    have := congrArg UInt64.toNat e
    rw [octa_byte (by omega) hk] at this
    omega

theorem Cells.unspill (c : Cells t (s+1) top r m) (cap : s+1 ≤ stackCapOctas)
    (fit : top-s ≤ lringSize) : Cells t s top (r.unspill m) m := by
  have eq : r.rS - 8 = addr s := by
    rw [addr_eq c.ptr cap, ← addr_next, UInt64.add_sub_cancel]
  simp only [Ring.unspill, eq, Ring.putLocal, slot_addr (show s ≤ stackCapOctas by omega)]
  refine ⟨addr_nat (by omega), fun i hi => c.mem i (by omega), ?_⟩
  intro i hi b
  rw [getD_set _ _ (by rw [r.hLring]; exact Nat.mod_lt _ (by decide))]
  by_cases e : s = i
  · subst i
    rw [ite_eq_left rfl, c.mem _ (by omega) b]
  · rw [ite_eq_right, c.ring _ (by omega) b]
    unfold lringSize at *
    omega

/-- Only the surviving prefix is carried through this loop. In particular
the bound concerns the final frontier, even when some unspills are dead. -/
theorem Cells.restore (c : Cells t s top r m) (k : Nat) (le : k ≤ s)
    (cap : s ≤ stackCapOctas) (fit : top-(s-k) ≤ lringSize) :
    Cells t (s-k) top (r.restore m k) m ∧
    (r.restore m k).rO = r.rO ∧ (r.restore m k).rL = r.rL ∧
    (r.restore m k).rG = r.rG ∧ (r.restore m k).globals = r.globals := by
  induction k generalizing s r with
  | zero => exact ⟨c, rfl, rfl, rfl, rfl⟩
  | succ k ih =>
    cases s with
    | zero => omega
    | succ s => rw [Nat.succ_sub_succ_eq_sub, Ring.restore]; exact ih (c.unspill cap (by omega)) (by omega) (by omega) (by omega)

end MMIXWare

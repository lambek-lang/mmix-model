import MMIX.Logic.WpSound
import MMIXWare.Mmo.Resolve
import MMIXWare.Proofs.RingLemmas

namespace MMIXWare
open MMIX

def argSlotSize (arg : ByteArray) : Nat := 8 * (1 + arg.size / 8)

def argSpace (xs : List ByteArray) : Nat := (xs.map argSlotSize).sum

def argAddr (args : LaunchArgs) (i : Nat) : UInt64 :=
  poolBase + (8 * (args.argv.length + 2) + argSpace (args.argv.take i)).toUInt64

def poolEnd (args : LaunchArgs) : UInt64 :=
  poolBase + (8 * (args.argv.length + 2) + argSpace args.argv).toUInt64

theorem size_lt_argSlotSize (arg : ByteArray) : arg.size < argSlotSize arg := by
  unfold argSlotSize
  omega

/-- Exact layout of Pool_Segment `[poolBase, stackBase)` established by
`loadImage`: initial pool break at `M8[poolBase]`, null-terminated `argv`
pointer table at `poolBase + 8`, zero-padded octabyte-aligned argument
strings, and clean zeroed free pool `[poolEnd args, stackBase)`. -/
structure PoolAt (args : LaunchArgs) (m : Mem) : Prop where
  poolPtr : m.readBE .octa poolBase = poolEnd args
  argvPtr : ∀ i, i < args.argv.length →
    m.readBE .octa (poolBase + 8 * (i + 1).toUInt64) = argAddr args i
  argvNull : m.readBE .octa (poolBase + 8 * (args.argv.length + 1).toUInt64) = 0
  argvByte : ∀ i (hi : i < args.argv.length), ∀ j < argSlotSize args.argv[i],
    m.get (argAddr args i + j.toUInt64) =
      if hj : j < args.argv[i].size then args.argv[i][j] else 0
  freePool : ∀ p : UInt64,
    (poolEnd args).toNat ≤ p.toNat → p.toNat < stackBase.toNat → m.get p = 0

structure LaunchArgsWF (args : LaunchArgs) : Prop where
  argc : args.argv.length < 2^32
  fits : poolBase.toNat + 8*(args.argv.length+2) + argSpace args.argv ≤ stackBase.toNat

structure StartsAt (img : CanonicalImage) (args : LaunchArgs) (a : ArchState) : Prop where
  pc : a.pc = img.main
  ra : a.rA = {}
  ord : a.ordSp = {}
  rg : a.regs.rG = img.rG
  stack : a.regs.stack = []
  locals : a.regs.locals = [args.argv.length.toUInt64, poolBase+8]
  globals : ∀ k, img.rG.val ≤ k → k < 256 → a.regs.globals.getD k 0 = img.globals.getD k 0
  static : ∀ p : UInt64, p.toNat < poolBase.toNat → a.mem.get p = img.toMem.get p
  pool : PoolAt args a.mem

namespace Bootstrap

private def outsidePool (p : UInt64) := p.toNat < poolBase.toNat ∨ stackBase.toNat ≤ p.toNat

private theorem offset_nat (p : UInt64) (i : Nat) (b : p.toNat + i ≤ stackBase.toNat) :
    (p + i.toUInt64).toNat = p.toNat + i := by
  simp [UInt64.toNat_add, Nat.toUInt64, stackBase] at b ⊢
  omega

private theorem octa_congr {m n : Mem} (p : UInt64) (b : p.toNat + 8 ≤ stackBase.toNat)
    (same : ∀ q : UInt64, p.toNat ≤ q.toNat → q.toNat < p.toNat + 8 → m.get q = n.get q) :
    m.readBE .octa p = n.readBE .octa p := by
  apply Mem.AgreesOn.readBE (F := fun q => p.toNat ≤ q.toNat ∧ q.toNat < p.toNat + 8)
    (fun q h => same q h.1 h.2)
  intro i hi
  change i < 8 at hi
  have e := offset_nat p i (by omega)
  change p.toNat ≤ (p + i.toUInt64).toNat ∧ (p + i.toUInt64).toNat < p.toNat + 8
  omega

private theorem octa_written (m : Mem) (p v : UInt64) :
    (m.writeBE .octa p v).readBE .octa p = v := by
  rw [Mem.readBE_writeBE, zeroExtend_octa]

private theorem write_outside (m : Mem) (p : UInt64) (bs : List UInt8)
    (b : p.toNat + bs.length ≤ stackBase.toNat) (q : UInt64)
    (gap : q.toNat < p.toNat ∨ p.toNat + bs.length ≤ q.toNat) :
    (m.writeBytes p bs).get q = m.get q := by
  apply Mem.write_preserves_outside
  intro i hi eq
  subst q
  have e : (p + UInt64.ofNat i).toNat = p.toNat + i := offset_nat p i (by omega)
  omega

private theorem octa_outside (m : Mem) (p v : UInt64) (b : p.toNat + 8 ≤ stackBase.toNat)
    (q : UInt64) (gap : q.toNat < p.toNat ∨ p.toNat + 8 ≤ q.toNat) :
    (m.writeBE .octa p v).get q = m.get q := by
  apply write_outside m p (encodeBE .octa v)
  · rw [encodeBE_length]; exact b
  · rw [encodeBE_length]; exact gap

private theorem read_byte (m : Mem) (p : UInt64) (bs : List UInt8)
    (eq : m.readBytes p bs.length = bs) (j : Nat) (hj : j < bs.length) :
    m.get (p + j.toUInt64) = bs[j] := by
  induction bs generalizing p j with
  | nil => simp at hj
  | cons x xs ih =>
    rw [List.length_cons, Mem.readBytes, List.cons.injEq] at eq
    cases j with
    | zero =>
      change m.get (p+0) = x
      rw [UInt64.add_zero]
      exact eq.1
    | succ j =>
      have e : p + (j+1).toUInt64 = p + 1 + j.toUInt64 := by
        rw [Nat.add_comm j 1]
        simp only [Nat.toUInt64, UInt64.ofNat_add, UInt64.ofNat_one, UInt64.add_assoc]
      rw [e]
      exact ih (p := p+1) (j := j) eq.2 (Nat.lt_of_succ_lt_succ hj)

private theorem pool_offset (n k : Nat) :
    poolBase + (8*n+k).toUInt64 = poolBase + 8*n.toUInt64 + k.toUInt64 := by
  change poolBase + UInt64.ofNat (8*n+k) =
    poolBase + UInt64.ofNat 8 * UInt64.ofNat n + UInt64.ofNat k
  rw [UInt64.ofNat_add, UInt64.ofNat_mul, UInt64.add_assoc]

private theorem ptr_next (p : UInt64) (i : Nat) :
    p + 8*(i+1).toUInt64 = p + 8 + 8*i.toUInt64 := by
  rw [Nat.add_comm i 1]
  simp only [Nat.toUInt64, UInt64.ofNat_add, UInt64.ofNat_one, UInt64.mul_add,
    UInt64.mul_one, UInt64.add_assoc]

private theorem str_next (s : UInt64) (x : ByteArray) (xs : List ByteArray) :
    s + (argSpace (x::xs)).toUInt64 =
      s + (argSlotSize x).toUInt64 + (argSpace xs).toUInt64 := by
  rw [show argSpace (x::xs) = argSlotSize x + argSpace xs by rfl]
  simp only [Nat.toUInt64, UInt64.ofNat_add, UInt64.add_assoc]

private structure ArgAt (m : Mem) (p s : UInt64) (x : ByteArray) : Prop where
  pointer : m.readBE .octa p = s
  bytes : ∀ j < argSlotSize x, m.get (s + j.toUInt64) =
    if hj : j < x.size then x[j] else 0

/-- Only the break, the remaining pointer entries and the remaining string
slots can change. In particular the null entry lies in a preserved gap. -/
private structure ArgsAt (m n : Mem) (p s : UInt64) (xs : List ByteArray) : Prop where
  preserve : ∀ q : UInt64,
    (q.toNat < poolBase.toNat ∨ poolBase.toNat + 8 ≤ q.toNat) →
    (q.toNat < p.toNat ∨ p.toNat + 8*xs.length ≤ q.toNat) →
    (q.toNat < s.toNat ∨ s.toNat + argSpace xs ≤ q.toNat) →
    n.get q = m.get q
  brk : n.readBE .octa poolBase = s + (argSpace xs).toUInt64
  arg : ∀ i (hi : i < xs.length),
    ArgAt n (p + 8*i.toUInt64) (s + (argSpace (xs.take i)).toUInt64) xs[i]

private theorem first_arg {x : ByteArray} {xs : List ByteArray} {m n : Mem} {p s : UInt64}
    (lo : poolBase.toNat + 8 ≤ p.toNat) (ptr : p.toNat + 8*(xs.length+1) ≤ s.toNat)
    (hi : s.toNat + argSlotSize x ≤ stackBase.toNat)
    (tail : ArgsAt ((m.writeBE .octa p s).writeBytes s x.data.toList) n
      (p+8) (s+(argSlotSize x).toUInt64) xs)
    (zeros : ∀ q : UInt64, s.toNat + x.size ≤ q.toNat → q.toNat < stackBase.toNat →
      ((m.writeBE .octa p s).writeBytes s x.data.toList).get q = 0) : ArgAt n p s x := by
  let u := m.writeBE .octa p s
  let v := u.writeBytes s x.data.toList
  have ep : (p+8).toNat = p.toNat + 8 := offset_nat p 8 (by omega)
  have es := offset_nat s (argSlotSize x) hi
  have len : x.data.toList.length = x.size := rfl
  have lt := size_lt_argSlotSize x
  have keepS := write_outside u s x.data.toList (by omega)
  constructor
  · refine (octa_congr (m := n) (n := u) p (by omega) ?_).trans (octa_written m p s)
    intro q l r
    exact (tail.preserve q (.inr (by omega)) (.inl (by omega)) (.inl (by omega))).trans
      (keepS q (.inl (by omega)))
  · intro j hj
    have ej := offset_nat s j (by omega)
    rw [tail.preserve (s + j.toUInt64) (.inr (by omega)) (.inr (by omega)) (.inl (by omega))]
    split
    · have bound : x.data.toList.length ≤ 2^64 := by
        simp [stackBase] at hi
        omega
      exact read_byte v s x.data.toList (Mem.readBytes_writeBytes u s _ bound) j (by omega)
    · exact zeros (s + j.toUInt64) (by omega) (by omega)

private theorem args_ok (xs : List ByteArray) (m : Mem) (p s : UInt64)
    (lo : poolBase.toNat + 8 ≤ p.toNat) (ptr : p.toNat + 8*xs.length ≤ s.toNat)
    (hi : s.toNat + argSpace xs ≤ stackBase.toNat)
    (zero : ∀ q : UInt64, s.toNat ≤ q.toNat → q.toNat < stackBase.toNat → m.get q = 0) :
    ∃ n, putArgs m p s xs = .ok n ∧ ArgsAt m n p s xs := by
  induction xs generalizing m p s with
  | nil =>
    refine ⟨m.writeBE .octa poolBase s, rfl, fun q gap _ _ =>
      octa_outside m poolBase s (by decide) q gap, ?_, fun i h => nomatch h⟩
    change (m.writeBE .octa poolBase s).readBE .octa poolBase = s + 0
    rw [UInt64.add_zero]
    exact octa_written m poolBase s
  | cons x xs ih =>
    rw [List.length_cons] at ptr
    rw [show argSpace (x::xs) = argSlotSize x + argSpace xs by rfl] at hi
    have ep : (p+8).toNat = p.toNat + 8 := offset_nat p 8 (by omega)
    have es := offset_nat s (argSlotSize x) (by omega)
    have len : x.data.toList.length = x.size := rfl
    have lt := size_lt_argSlotSize x
    let u := m.writeBE .octa p s
    let v := u.writeBytes s x.data.toList
    have keepP := octa_outside m p s (by omega)
    have keepS := write_outside u s x.data.toList (by omega)
    have zeros : ∀ q : UInt64, s.toNat + x.size ≤ q.toNat → q.toNat < stackBase.toNat →
        v.get q = 0 := by
      intro q l r
      exact (keepS q (.inr (by omega))).trans ((keepP q (.inr (by omega))).trans
        (zero q (by omega) r))
    obtain ⟨n, ok, tail⟩ := ih v (p+8) (s+(argSlotSize x).toUInt64) (by omega)
      (by omega) (by omega) (fun q l r => zeros q (by omega) r)
    refine ⟨n, ?_, ?_, ?_, ?_⟩
    · have safe : ¬s.toNat + argSlotSize x > stackBase.toNat := by omega
      unfold argSlotSize at safe
      rw [putArgs, ite_eq_right safe]
      exact ok
    · intro q g b c
      rw [List.length_cons] at b
      rw [show argSpace (x::xs) = argSlotSize x + argSpace xs by rfl] at c
      exact (tail.preserve q g (by omega) (by omega)).trans
        ((keepS q (by omega)).trans (keepP q (by omega)))
    · rw [str_next]
      exact tail.brk
    · intro i h
      cases i with
      | zero =>
        change ArgAt n (p + 8*0) (s + 0) x
        rw [UInt64.mul_zero, UInt64.add_zero, UInt64.add_zero]
        exact first_arg (x := x) (m := m) lo ptr (by omega) tail zeros
      | succ i =>
        have b : i < xs.length := Nat.lt_of_succ_lt_succ h
        change ArgAt n (p + 8*(i+1).toUInt64) (s + (argSpace (x::xs.take i)).toUInt64) xs[i]
        rw [ptr_next, str_next]
        exact tail.arg i b

private theorem split_octa (m : Mem) (p : UInt64) :
    m.readBE .octa p = m.readBE .tetra p * 4294967296 + m.readBE .tetra (p+4) := by
  let d (a b c d : UInt8) := d.toNat + 256*(c.toNat + 256*(b.toNat + 256*(a.toNat + 256*0)))
  let q := p+1+1+1+1
  have eq : p+4 = q := by simp [q, UInt64.add_assoc]
  rw [eq]
  let a := m.get p
  let b := m.get (p+1)
  let c := m.get (p+1+1)
  let e := m.get (p+1+1+1)
  let f := m.get q
  let g := m.get (q+1)
  let h := m.get (q+1+1)
  let i := m.get (q+1+1+1)
  change (i.toNat+256*(h.toNat+256*(g.toNat+256*(f.toNat+256*d a b c e)))).toUInt64 =
    (d a b c e).toUInt64 * 4294967296 + (d f g h i).toUInt64
  rw [show (4294967296 : UInt64) = (4294967296 : Nat).toUInt64 by rfl]
  simp only [Nat.toUInt64, ← UInt64.ofNat_mul, ← UInt64.ofNat_add]
  apply congrArg UInt64.ofNat
  unfold d
  omega

private theorem zero_halves {m : Mem} {p : UInt64} (h : m.readBE .octa p = 0) :
    m.readBE .tetra p = 0 ∧ m.readBE .tetra (p+4) = 0 := by
  have eq := encodeBE_decodeBE .octa (m.readBytes p 8) (by simp [Mem.readBytes]; rfl)
  unfold Mem.readBE at h
  rw [show (8 : Nat) = Width.octa.byteWidth from rfl, h] at eq
  have e : p+4 = p+1+1+1+1 := by simp [UInt64.add_assoc]
  rw [e]
  constructor
  · exact congrArg (fun l => decodeBE (l.take 4)) eq.symm
  · exact congrArg (fun l => decodeBE (l.drop 4)) eq.symm

private theorem write_lo (m : Mem) (p v : UInt64) (h : m.readBE .octa p = 0)
    (hv : v.toNat < 2^32) : (m.writeBE .tetra (p+4) v).readBE .octa p = v := by
  rw [split_octa, Mem.readBE_writeBE, Mem.writeBE_preserves_disjoint, (zero_halves h).1,
    UInt64.zero_mul, UInt64.zero_add]
  · apply UInt64.toNat_inj.mp
    simp [zeroExtend, Width.byteWidth, Nat.toUInt64]
    omega
  · intro i hi j hj eq
    rw [UInt64.add_assoc, UInt64.add_right_inj] at eq
    change i < 4 at hi
    change j < 4 at hj
    have := congrArg UInt64.toNat eq
    simp [UInt64.toNat_add, UInt64.toNat_ofNat'] at this
    omega

private theorem write_hi (m : Mem) (p : UInt64) (g : Fin 256) (h : m.readBE .octa p = 0) :
    (m.writeBE .tetra p (g.val.toUInt64 * 2^24)).readBE .octa p = g.val.toUInt64 * 2^56 := by
  rw [split_octa, Mem.readBE_writeBE, Mem.writeBE_preserves_disjoint, (zero_halves h).2,
    UInt64.add_zero]
  · apply UInt64.toNat_inj.mp
    rw [show (2^24 : UInt64) = 16777216 by decide, show (2^56 : UInt64) = 72057594037927936 by decide]
    simp [zeroExtend, Width.byteWidth, Nat.toUInt64, UInt64.toNat_mul]
    omega
  · intro i hi j hj eq
    rw [UInt64.add_assoc, UInt64.add_right_inj] at eq
    change i < 4 at hi
    change j < 4 at hj
    have := congrArg UInt64.toNat eq
    simp [UInt64.toNat_add, UInt64.toNat_ofNat'] at this
    omega

/-- The synthetic context occupies fewer than 256 slots even at G = 32.
Track every octa, including the untouched zero slots for ordinary specials. -/
private structure Frame (img : CanonicalImage) (m : Mem) (f : Nat → UInt64)
    (limit : UInt64 := stackBase) : Prop where
  static : Mem.AgreesOn (fun p => p.toNat < limit.toNat) m img.toMem
  slot : ∀ i, i < 256 → m.readBE .octa (addr i) = f i

private theorem slot_nat {i : Nat} (hi : i < 256) :
    (addr i).toNat = stackBase.toNat + 8*i := addr_nat (by unfold stackCapOctas; omega)

private theorem Frame.put {img : CanonicalImage} {m : Mem} {f : Nat → UInt64}
    (h : Frame img m f) (w : Width) (a x : UInt64) (i : Nat) (v : UInt64)
    (b : i < 256) (lo : (addr i).toNat ≤ a.toNat) (hi : a.toNat+w.byteWidth ≤ (addr i).toNat+8)
    (eq : (m.writeBE w a x).readBE .octa (addr i) = v) :
    Frame img (m.writeBE w a x) (fun j => if j = i then v else f j) := by
  rw [slot_nat b] at lo hi
  refine ⟨h.static.writeBE w a x ?_, ?_⟩
  · intro k hk
    simp [UInt64.toNat_add, UInt64.toNat_ofNat', stackBase] at lo hi ⊢
    omega
  intro j hj
  split
  · subst j; exact eq
  rw [Mem.writeBE_preserves_disjoint, h.slot j hj]
  intro k hk l hl e
  have := congrArg UInt64.toNat e
  rw [UInt64.toNat_add, UInt64.toNat_add, slot_nat hj] at this
  simp [UInt64.toNat_ofNat', stackBase, Width.byteWidth] at this hk hi lo hl
  omega

private theorem Frame.full {img : CanonicalImage} {m : Mem} {f : Nat → UInt64}
    (h : Frame img m f) (i : Nat) (v : UInt64) (b : i < 256) :
    Frame img (m.writeBE .octa (addr i) v) (fun j => if j = i then v else f j) := by
  apply h.put _ _ _ _ _ b (Nat.le_refl _) (Nat.le_refl _)
  exact octa_written _ _ _

private def header (argc : Nat) (i : Nat) : UInt64 :=
  if i = 2 then 2 else if i = 1 then poolBase+8 else if i = 0 then argc.toUInt64 else 0

private def initial (img : CanonicalImage) (argc : Nat) : Mem :=
  let m := img.toMem.writeBE .tetra (stackBase+4) argc.toUInt64
  let m := m.writeBE .octa (stackBase+8) (poolBase+8)
  m.writeBE .tetra (stackBase+20) 2

private theorem initial_frame {img : CanonicalImage} (hi : CanonicalImageWF img)
    {argc : Nat} (ha : argc < 2^32) : Frame img (initial img argc) (header argc) := by
  have empty : Frame img img.toMem (fun _ => 0) := by
    refine ⟨fun _ _ => rfl, fun i b => ?_⟩
    have eq : Mem.AgreesOn (fun p => poolBase.toNat ≤ p.toNat) img.toMem Mem.empty :=
      fun p hp => hi.empty_above p hp
    rw [Mem.AgreesOn.readBE eq]
    · rfl
    intro k hk
    rw [UInt64.toNat_add, slot_nat b]
    simp [Width.byteWidth, poolBase, stackBase, UInt64.toNat_ofNat'] at hk ⊢
    omega
  have a := empty.put .tetra (stackBase+4) argc.toUInt64 0 argc.toUInt64
    (by decide) (by decide) (by decide)
    (write_lo _ (addr 0) _ (empty.slot 0 (by decide)) (by simp [Nat.toUInt64]; omega))
  have b := a.full 1 (poolBase+8) (by decide)
  exact b.put .tetra (stackBase+20) 2 2 2 (by decide) (by decide) (by decide)
    (write_lo _ (addr 2) _ (b.slot 2 (by decide)) (by decide))

private def globalFrame (img : CanonicalImage) (argc n : Nat) :=
  (List.range n).foldl (fun m i =>
    m.writeBE .octa (stackBase+24+8*i.toUInt64) (img.globals.getD (img.rG.val+i) 0))
    (initial img argc)

private def contents (img : CanonicalImage) (argc n i : Nat) :=
  if 3 ≤ i ∧ i < 3+n then img.globals.getD (img.rG.val+(i-3)) 0 else header argc i

private theorem global_frame {img : CanonicalImage} (hi : CanonicalImageWF img)
    {argc : Nat} (ha : argc < 2^32) (n : Nat) (hn : n ≤ 224) :
    Frame img (globalFrame img argc n) (contents img argc n) := by
  induction n with
  | zero =>
    have e : contents img argc 0 = header argc := by
      funext i; rw [contents, ite_eq_right (by omega)]
    rw [e, globalFrame, List.range_zero, List.foldl_nil]
    exact initial_frame hi ha
  | succ n ih =>
    have eq : globalFrame img argc (n+1) = (globalFrame img argc n).writeBE .octa
        (addr (3+n)) (img.globals.getD (img.rG.val+n) 0) := by
      rw [← addr_add]
      simp only [globalFrame, show addr 3 = stackBase + 24 by rfl, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    rw [eq]
    have h := (ih (by omega)).full (3+n) (img.globals.getD (img.rG.val+n) 0) (by omega)
    refine ⟨h.static, fun i b => ?_⟩
    rw [h.slot i b]
    by_cases e : i = 3+n
    · subst i
      simp [contents, show 3+n < 3+(n+1) by omega]
    · rw [ite_eq_right e, contents, contents]
      split <;> split <;> first | rfl | omega

private def topIndex (img : CanonicalImage) := 3 + (256-img.rG.val+12)

private def frameMem (img : CanonicalImage) (argc : Nat) :=
  (globalFrame img argc (256-img.rG.val)).writeBE .tetra (addr (topIndex img))
    (img.rG.val.toUInt64 * 2^24)

private def layout (img : CanonicalImage) (argc i : Nat) :=
  if i = topIndex img then img.rG.val.toUInt64 * 2^56 else contents img argc (256-img.rG.val) i

private theorem complete {img : CanonicalImage} (hi : CanonicalImageWF img)
    {argc : Nat} (ha : argc < 2^32) : Frame img (frameMem img argc) (layout img argc) := by
  have := img.hG_lo
  have b : topIndex img < 256 := by unfold topIndex; omega
  have h := global_frame hi ha (256-img.rG.val) (by omega)
  apply h.put .tetra (addr (topIndex img)) _ _ _ b (Nat.le_refl _) (by change _+4 ≤ _+8; omega)
  apply write_hi _ _ img.rG
  rw [h.slot _ b]
  simp [contents, header, topIndex, show ¬3+(256-img.rG.val+12) < 3+(256-img.rG.val) by omega]
  rw [ite_eq_right (by omega), ite_eq_right (by omega)]

private theorem launch_frame {img : CanonicalImage} {args : LaunchArgs}
    (hi : CanonicalImageWF img) (ha : LaunchArgsWF args) :
    ∃ m, putArgs (frameMem img args.argv.length) (poolBase+8)
        (poolBase+8*(args.argv.length+2).toUInt64) args.argv = .ok m ∧
      Frame img m (layout img args.argv.length) poolBase ∧ PoolAt args m := by
  let s := poolBase + 8*(args.argv.length+2).toUInt64
  have argc := ha.argc
  have e : s.toNat = poolBase.toNat + 8*(args.argv.length+2) := by
    simp [s, poolBase, UInt64.toNat_add, UInt64.toNat_mul, Nat.toUInt64]; omega
  have d : (poolBase+8).toNat = poolBase.toNat + 8 := by decide
  have fit : s.toNat + argSpace args.argv ≤ stackBase.toNat := by rw [e]; exact ha.fits
  have f := complete hi ha.argc
  have zero : ∀ q : UInt64, poolBase.toNat ≤ q.toNat → q.toNat < stackBase.toNat →
      (frameMem img args.argv.length).get q = 0 :=
    fun q l r => (f.static q r).trans (hi.empty_above q l)
  obtain ⟨m, ok, h⟩ := args_ok args.argv (frameMem img args.argv.length) (poolBase+8) s
    (by omega) (by omega) fit (fun q l r => zero q (by omega) r)
  have eq : Mem.AgreesOn outsidePool m (frameMem img args.argv.length) := by
    intro q gap
    unfold outsidePool at gap
    exact h.preserve q (by omega) (by omega) (by omega)
  have end_eq : poolEnd args = s + (argSpace args.argv).toUInt64 :=
    pool_offset (args.argv.length+2) (argSpace args.argv)
  have entry (i : Nat) (b : i < args.argv.length) :
      ArgAt m (poolBase + 8*(i+1).toUInt64) (argAddr args i) args.argv[i] := by
    have start : argAddr args i = s + (argSpace (args.argv.take i)).toUInt64 :=
      pool_offset (args.argv.length+2) (argSpace (args.argv.take i))
    rw [ptr_next, start]
    exact h.arg i b
  refine ⟨m, ok, ⟨fun p hp => (eq p (.inl hp)).trans (f.static p (by omega)), ?_⟩,
    h.brk.trans end_eq.symm, fun i b => (entry i b).pointer, ?_, fun i b => (entry i b).bytes, ?_⟩
  · intro i b
    rw [Mem.AgreesOn.readBE eq, f.slot i b]
    intro k hk
    right
    rw [UInt64.toNat_add, slot_nat b]
    simp [Width.byteWidth, stackBase, UInt64.toNat_ofNat'] at hk ⊢
    omega
  · let t := poolBase + 8*(args.argv.length+1).toUInt64
    have et : t.toNat = poolBase.toNat + 8*(args.argv.length+1) := by
      simp [t, poolBase, UInt64.toNat_add, UInt64.toNat_mul, Nat.toUInt64]; omega
    refine (octa_congr (m := m) (n := Mem.empty) t (by omega) ?_).trans rfl
    intro q l r
    exact (h.preserve q (.inr (by omega)) (.inr (by omega)) (.inl (by omega))).trans
      (zero q (by omega) (by omega))
  · intro q l r
    rw [end_eq, offset_nat s _ fit] at l
    exact (h.preserve q (.inr (by omega)) (.inr (by omega)) (.inr l)).trans
      (zero q (by omega) r)

variable {img : CanonicalImage} {argc : Nat} {m : Mem}

private theorem specials (f : Frame img m (layout img argc) poolBase) (ks : List ISA.OrdSpecial)
    (len : ks.length ≤ 12) :
    ks.foldl (fun (sp, p) k => (sp.set k (m.readBE .octa (p-8)), p-8))
      (({} : OrdSpecials), addr (3+(256-img.rG.val)+ks.length)) =
      ({}, addr (3+(256-img.rG.val))) := by
  induction ks with
  | nil => rfl
  | cons k ks ih =>
    rw [List.length_cons] at len
    have := img.hG_lo
    have z : m.readBE .octa (addr (3+(256-img.rG.val)+ks.length)) = 0 := by
      rw [f.slot _ (by omega), layout, ite_eq_right (by unfold topIndex; omega),
        contents, ite_eq_right (by omega), header, ite_eq_right (by omega),
        ite_eq_right (by omega), ite_eq_right (by omega)]
    have sp : ({} : OrdSpecials).set k 0 = {} := OrdSpecials.set_zero_default k
    simp only [List.foldl_cons, List.length_cons, ← Nat.add_assoc, ← addr_next,
      UInt64.add_sub_cancel, z, sp]
    exact ih (by omega)

private def readGlobals (img : CanonicalImage) (m : Mem) (n : Nat) :=
  (List.range n).foldl (fun a i => a.setIfInBounds (img.rG.val+i)
    (m.readBE .octa (addr 3+8*i.toUInt64))) (Array.replicate 256 0)

private theorem globals (f : Frame img m (layout img argc) poolBase) (n : Nat) (b : n ≤ 256-img.rG.val) :
    (readGlobals img m n).size = 256 ∧
    ∀ k, img.rG.val ≤ k → k < img.rG.val+n →
      img.globals.getD k 0 = (readGlobals img m n).getD k 0 := by
  induction n with
  | zero => exact ⟨by simp [readGlobals], fun k lo hi => by omega⟩
  | succ n ih =>
    have := img.hG_lo
    obtain ⟨sz, eq⟩ := ih (by omega)
    have step : readGlobals img m (n+1) = (readGlobals img m n).setIfInBounds (img.rG.val+n)
        (img.globals.getD (img.rG.val+n) 0) := by
      simp only [readGlobals, List.range_succ, List.foldl_append, List.foldl_cons,
        List.foldl_nil, addr_add]
      rw [f.slot _ (by omega), layout, ite_eq_right (by unfold topIndex; omega), contents,
        ite_eq_left (by omega), Nat.add_sub_cancel_left]
    rw [step]
    refine ⟨by simp [sz], fun k lo hi => ?_⟩
    rw [getD_set _ _ (by omega)]
    split
    · subst k; rfl
    · exact eq k lo (by omega)

private def regs (img : CanonicalImage) (argc : Nat) : ArchRegs :=
  ⟨img.rG, img.hG_lo, [argc.toUInt64, poolBase+8], Nat.le_trans (by decide : 2 ≤ 32) img.hG_lo,
    img.globals, img.size_globals, [], by decide, by simp [savedDepth, stackCapOctas]⟩

private theorem get_slot (xs : Array UInt64) (v p : UInt64) (k : Nat)
    (len : xs.size = lringSize) :
    (xs.setIfInBounds (Ring.slot p) v).getD k 0 =
      if Ring.slot p = k then v else xs.getD k 0 :=
  getD_set _ _ (by rw [len]; exact Nat.mod_lt _ (by decide)) _

private theorem restore (f : Frame img m (layout img argc) poolBase) :
    ∃ r, Ring.unsaveCtx {} m {} (addr (topIndex img)) = (r, {}, {}) ∧
      RingRefines (regs img argc) r m := by
  have g := img.hG_lo
  have b : topIndex img < 256 := by unfold topIndex; omega
  have align := Sem.alignAddr_of_aligned .octa (addr (topIndex img)) (by
    rw [slot_nat b]; simp [stackBase, Width.byteWidth])
  have top := f.slot _ b
  rw [layout, ite_eq_left rfl] at top
  have rg : max 32 ((img.rG.val.toUInt64 * 2^56).toNat / 2^56) = img.rG.val := by
    rw [show (2^56 : UInt64) = 72057594037927936 by decide]
    simp [UInt64.toNat_mul, Nat.toUInt64]; omega
  have ra : Arith.WareStatus.ofUInt64Mod (img.rG.val.toUInt64 * 2^56) = {} := by
    have zero : ({} : Arith.WareStatus).toUInt64 = 0 := rfl
    simpa only [zero, UInt64.add_zero] using Arith.WareStatus.ofUInt64Mod_add_high img.rG.val {}
  have sp := specials f Ring.saved.reverse (by decide)
  rw [show (3+(256-img.rG.val)+Ring.saved.reverse.length) = topIndex img by
    rw [show Ring.saved.reverse.length = 12 by rfl]; unfold topIndex; omega] at sp
  have l0 : m.readBE .octa (addr 0) = argc.toUInt64 := by
    rw [f.slot _ (by decide), layout, ite_eq_right (by unfold topIndex; omega)]; rfl
  have l1 : m.readBE .octa (addr 1) = poolBase+8 := by
    rw [f.slot _ (by decide), layout, ite_eq_right (by unfold topIndex; omega)]; rfl
  have l2 : m.readBE .octa (addr 2) = 2 := by
    rw [f.slot _ (by decide), layout, ite_eq_right (by unfold topIndex; omega)]; rfl
  obtain ⟨sz, agree⟩ := globals f (256-img.rG.val) (Nat.le_refl _)
  let r : Ring := { rG := img.rG.val, rS := addr 3, globals := readGlobals img m (256-img.rG.val), hGlob := sz }
  let u := (r.unspill m).restore m 2
  have p3 : addr 3-8 = addr 2 := by decide
  have p2 : addr 2-8 = addr 1 := by decide
  have p1 : addr 1-8 = addr 0 := by decide
  have count : ((r.unspill m).lring.getD (Ring.slot (r.unspill m).rS) 0).toUInt8.toNat = 2 := by
    simp only [r, Ring.unspill, Ring.putLocal, p3, l2]
    rw [get_slot _ _ _ _ (by simp), ite_eq_left rfl]
    rfl
  refine ⟨{u with rO := u.rS, rL := 2}, ?_, ?_⟩
  · simp only [r, readGlobals] at count
    simp only [Ring.unsaveCtx, Ring.unsaveBody, align, top, rg, ra, sp, ← addr_add, UInt64.add_sub_cancel,
      count, Nat.min_eq_left (show 2 ≤ img.rG.val by omega)]
    rfl
  · have us : u.rS = stackBase := by
      simp only [u, Ring.restore, Ring.unspill, r, p3, p2, p1]; rfl
    refine ⟨⟨rfl, fun k lo hi => agree k lo (by omega)⟩, rfl, ?_, 0,
      Nat.le_refl _, by change 2 < 256; decide, ?_, fun _ h => by omega, ?_⟩
    · exact congrArg UInt64.toNat us
    · exact congrArg UInt64.toNat us
    · intro i _ hi
      change i < 2 at hi
      simp only [u, Ring.restore, Ring.unspill, Ring.putLocal, r, p3, p2, p1, l0, l1, l2]
      have : i = 0 ∨ i = 1 := by omega
      rw [get_slot _ _ _ _ (by simp), get_slot _ _ _ _ (by simp), get_slot _ _ _ _ (by simp)]
      rcases this with rfl | rfl <;> rfl

end Bootstrap
open Bootstrap

theorem loadStart {img : CanonicalImage} {args : LaunchArgs}
    (hi : CanonicalImageWF img) (ha : LaunchArgsWF args) :
    ∃ a w, loadBytes (emit img) args = .ok w ∧ ArchRefines a w ∧ StartsAt img args a := by
  obtain ⟨m, hm, f, pool⟩ := launch_frame hi ha
  obtain ⟨r, hr, ref⟩ := restore f
  refine ⟨{pc := img.main, regs := regs img args.argv.length, mem := m},
    {pc := img.main, ring := r, mem := m}, ?_,
    ⟨rfl, rfl, rfl, rfl, rfl, .refl _, ref⟩,
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ _ => rfl, f.static, pool⟩⟩
  have hook : m.readBE .tetra 0xf0 = 0 := by
    rw [Mem.AgreesOn.readBE f.static, hi.noHook]
    intro i hi
    simp [poolBase, UInt64.toNat_add, UInt64.toNat_ofNat', Width.byteWidth] at hi ⊢
    omega
  have top : stackBase+24+8*(256-img.rG.val+12).toUInt64 = addr (topIndex img) := by
    rw [topIndex, ← addr_add]; rfl
  simp only [loadBytes, parse_emit img, bind, Except.bind, resolve_canonical_eq img hi]
  simp only [frameMem, globalFrame, initial] at hm
  simp only [loadImage, Nat.not_le_of_lt ha.argc, ↓reduceIte, top, hm, bind, Except.bind, hook, hr]
  rfl

end MMIXWare

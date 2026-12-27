import MMIX.Sem.ArchHandler
import MMIXWare.Machine.WareHandler

namespace MMIX.ArchRegs

def flattenSaved : List SavedFrame → List UInt64
  | [] => []
  | f :: fs => flattenSaved fs ++ f.saved ++ [f.saved.length.toUInt64]

def flatten (a : ArchRegs) := flattenSaved a.stack ++ a.locals

@[simp] theorem length_flattenSaved (fs : List SavedFrame) :
    (flattenSaved fs).length = savedDepth fs := by
  induction fs <;> simp_all [flattenSaved, savedDepth, Nat.add_assoc]

@[simp] theorem length_flatten (a : ArchRegs) :
    a.flatten.length = savedDepth a.stack + a.locals.length := by simp [flatten]

end MMIX.ArchRegs

namespace MMIXWare
open MMIX

def UserEq (m n : Mem) := ∀ p : UInt64, p.toNat < stackBase.toNat → m.get p = n.get p

def addr (i : Nat) := stackBase + 8 * i.toUInt64

/-- Only indices below top are live. During restore, top may even be
below the spill frontier. No constraint is imposed on dead slots. -/
structure Cells (t : List UInt64) (s top : Nat) (r : Ring) (m : Mem) : Prop where
  ptr : r.rS.toNat = stackBase.toNat + 8*s
  mem : ∀ i, i < s → i < top → m.readBE .octa (addr i) = t[i]?.getD 0
  ring : ∀ i, s ≤ i → i < top → r.lring.getD (i % lringSize) 0 = t[i]?.getD 0

structure Globals (a : ArchRegs) (r : Ring) : Prop where
  rg : r.rG = a.rG.val
  agree : ∀ k, a.rG.val ≤ k → k < 256 → a.globals.getD k 0 = r.globals.getD k 0

/-- During global PUSH the extra hole can spill one more octa before
rO advances. In steady state the frontier is bounded by d itself. -/
structure Window (a : ArchRegs) (d l limit : Nat) (t : List UInt64) (r : Ring) (m : Mem) : Prop where
  globals : Globals a r
  rl : r.rL = l
  ptr : r.rO.toNat = stackBase.toNat + 8*d
  live : ∃ s, s ≤ limit ∧ d+l-s < lringSize ∧ Cells t s (d+l) r m

def RingRefines (a : ArchRegs) (r : Ring) (m : Mem) :=
  Window a (savedDepth a.stack) a.locals.length (savedDepth a.stack) a.flatten r m

/-- The steady-state specification has no default values on the abstract
side. The dependent indices follow from the frontier and flattening laws. -/
theorem RingRefines.iff_pointwise {a : ArchRegs} {r : Ring} {m : Mem} :
    RingRefines a r m ↔
      r.rG = a.rG.val ∧ r.rL = a.locals.length ∧
      (∀ k, a.rG.val ≤ k → k < 256 → a.globals.getD k 0 = r.globals.getD k 0) ∧
      ∃ (s : Nat) (hs : s ≤ savedDepth a.stack),
        r.rO.toNat = stackBase.toNat + 8 * savedDepth a.stack ∧
        r.rS.toNat = stackBase.toNat + 8 * s ∧
        savedDepth a.stack + a.locals.length - s < lringSize ∧
        (∀ i, (hi : i < s) → m.readBE .octa (addr i) =
          a.flatten[i]'(by rw [ArchRegs.length_flatten]; omega)) ∧
        (∀ i, s ≤ i → (hi : i < savedDepth a.stack + a.locals.length) →
          r.lring.getD (i % lringSize) 0 = a.flatten[i]'(by simpa using hi)) := by
  have get (i : Nat) (hi : i < savedDepth a.stack + a.locals.length) :
      a.flatten[i]?.getD 0 = a.flatten[i]'(by simpa using hi) := by
    rw [List.getElem?_eq_getElem (by simpa using hi)]
    rfl
  constructor
  · intro h
    obtain ⟨s, hs, occ, c⟩ := h.live
    refine ⟨h.globals.rg, h.rl, h.globals.agree, s, hs, h.ptr, c.ptr, occ, ?_, ?_⟩
    · intro i hi
      rw [c.mem i hi (by omega), get i (by omega)]
    · intro i le hi
      rw [c.ring i le hi, get i hi]
  · rintro ⟨rg, rl, agree, s, hs, po, ps, occ, mem, ring⟩
    refine ⟨⟨rg, agree⟩, rl, po, s, hs, occ, ps, ?_, ?_⟩
    · intro i hi b
      rw [get i b, mem i hi]
    · intro i le hi
      rw [get i hi, ring i le hi]

structure ArchRefines (a : ArchState) (w : WareState) : Prop where
  pc : a.pc = w.pc
  ord : a.ordSp = w.ordSp
  ra : w.rA = a.rA.toWare
  round : w.curRound = a.rA.round
  pending : w.pending = none
  mem : UserEq a.mem w.mem
  ring : RingRefines a.regs w.ring w.mem

end MMIXWare

import MMIX.Sem.ArchState
import MMIX.Sem.Exec
import MMIX.Logic.Wp

namespace MMIXWare
open MMIX ISA

def lringSize : Nat := 256

/-- Concrete 256-slot circular register ring. Size invariants are
intrinsic `Prop` fields (zero runtime cost, no extrinsic size debt). -/
structure Ring where
  lring : Array UInt64 := Array.replicate lringSize 0
  hLring : lring.size = lringSize := by simp
  rO : UInt64 := stackBase
  rS : UInt64 := stackBase
  rL : Nat := 0
  rG : Nat := 255
  globals : Array UInt64 := Array.replicate 256 0
  hGlob : globals.size = 256 := by simp

namespace Ring

def slot (addr : UInt64) : Nat := addr.toNat / 8 % lringSize

def putLocal (r : Ring) (addr v : UInt64) : Ring :=
  { r with lring := r.lring.setIfInBounds (slot addr) v, hLring := by simp [r.hLring] }

def readReg (r : Ring) (x : Reg) : UInt64 :=
  let i := x.idx.toNat
  if i ≥ r.rG then r.globals.getD i 0
  else if i < r.rL then r.lring.getD (slot (r.rO + 8*i.toUInt64)) 0
  else 0

/-- Only for allocated destinations. Allocation is a separate lifecycle effect. -/
def writeReg (r : Ring) (x : Reg) (v : UInt64) : Ring :=
  if x.idx.toNat ≥ r.rG then
    { r with globals := r.globals.setIfInBounds x.idx.toNat v, hGlob := by simp [r.hGlob] }
  else r.putLocal (r.rO + 8*x.idx.toUInt64) v

def spill (r : Ring) (m : Mem) : Ring × Mem :=
  let v := r.lring.getD (slot r.rS) 0
  ({ r with rS := r.rS + 8 }, m.writeBE .octa r.rS v)

def unspill (r : Ring) (m : Mem) : Ring :=
  let a := r.rS - 8
  { r.putLocal a (m.readBE .octa a) with rS := a }

/-- Equality of the two ring indices after allocation means full, even
when allocating the extra hole for PUSHJ at L = G = 255. -/
def grow (r : Ring) (m : Mem) (v : UInt64) : Ring × Mem :=
  let a := r.rO + 8*r.rL.toUInt64
  let r := { r.putLocal a v with rL := r.rL + 1 }
  if slot (a + 8) = slot r.rS then r.spill m else (r, m)

def growMany (r : Ring) (m : Mem) : Nat → Ring × Mem
  | 0 => (r, m)
  | n+1 =>
    let (r, m) := r.grow m 0
    growMany r m n

def ensureDest (r : Ring) (m : Mem) (x : Reg) : Ring × Mem :=
  if x.idx.toNat ≥ r.rG then (r, m) else r.growMany m (x.idx.toNat + 1 - r.rL)

/-- The lifecycle has already allocated X when X < G. -/
def pushWindow (r : Ring) (m : Mem) (x : Reg) : Ring × Mem :=
  let h := if x.idx.toNat ≥ r.rG then r.rL else x.idx.toNat
  let (r, m) := if x.idx.toNat ≥ r.rG then r.grow m h.toUInt64
    else (r.putLocal (r.rO + 8*h.toUInt64) h.toUInt64, m)
  ({ r with rO := r.rO + 8*(h+1).toUInt64, rL := r.rL - (h+1) }, m)

def restore (r : Ring) (m : Mem) : Nat → Ring
  | 0 => r
  | n+1 => restore (r.unspill m) m n

def popWindow (r : Ring) (m : Mem) (x : UInt8) : Ring :=
  let n := x.toNat
  let principal := if n > 0 ∧ n ≤ r.rL then r.readReg ⟨x-1⟩ else 0
  let r := if r.rS = r.rO then r.unspill m else r
  let hole := r.rO - 8
  let h := (r.lring.getD (slot hole) 0).toUInt8.toNat
  let r := r.restore m (h+1 - ((r.rO-r.rS).toNat / 8))
  let l := min r.rG (h + min n (r.rL+1))
  let r := if h < l then r.putLocal hole principal else r
  { r with rL := l, rO := hole - 8*h.toUInt64 }

def shrinkRL (r : Ring) (v : UInt64) : Ring := { r with rL := min r.rL v.toNat }

def setRG (r : Ring) (v : UInt64) : Option Ring :=
  let g := v.toNat
  if 32 ≤ g ∧ g ≤ 255 ∧ r.rL ≤ g then
    let a := exposeGlobals r.globals r.rG g
    some { r with rG := g, globals := a, hGlob := by simp [a, r.hGlob] }
  else none

def saved : List OrdSpecial :=
  [.rB, .rD, .rE, .rH, .rJ, .rM, .rR, .rP, .rW, .rX, .rY, .rZ]

def flushRing (r : Ring) (m : Mem) : Nat → Ring × Mem
  | 0 => (r, m)
  | n+1 =>
    let (r, m) := r.spill m
    flushRing r m n

/-- Serialize the global and special registers above the flushed window. -/
def saveTail (r : Ring) (m : Mem) (base : UInt64) (sp : OrdSpecials) (ra : Arith.WareStatus)
    (x : Reg) : Ring × Mem :=
  let m := (List.range (256-r.rG)).foldl (fun m i =>
    m.writeBE .octa (base+8*i.toUInt64) (r.globals.getD (r.rG+i) 0)) m
  let b := base + 8*(256-r.rG).toUInt64
  let (m, top) := saved.foldl (fun (m, p) k =>
    (m.writeBE .octa p (sp.get k), p+8)) (m, b)
  let m := m.writeBE .octa top (r.rG.toUInt64 * 2^56 + ra.toUInt64)
  let r := { r with rO := top+8, rS := top+8, rL := 0 }
  (r.writeReg x top, m)

/-- MMIX-SIM §§102–105. The count occupies the low tetra of the
hole. SAVE leaves the old high tetra in place. -/
def saveCtx (r : Ring) (m : Mem) (sp : OrdSpecials) (ra : Arith.WareStatus) (x : Reg) : Ring × Mem :=
  let a := r.rO + 8*r.rL.toUInt64
  let old := r.lring.getD (slot a) 0
  let (r, m) := r.grow m (old - old.toUInt32.toUInt64 + r.rL.toUInt64)
  let (r, m) := r.flushRing m ((a+8-r.rS).toNat / 8)
  r.saveTail m (a+8) sp ra x

private theorem size_foldl_set (xs : Array UInt64) (ks : List Nat) (f : Nat → Nat)
    (val : Nat → UInt64) :
    (ks.foldl (fun a i => a.setIfInBounds (f i) (val i)) xs).size = xs.size := by
  induction ks generalizing xs with
  | nil => rfl
  | cons _ _ ih => simp [ih]

def unsaveBody (r : Ring) (m : Mem) (g : Nat) (base : UInt64) : Ring :=
  let globals := (List.range (256-g)).foldl (fun a i =>
    a.setIfInBounds (g+i) (m.readBE .octa (base+8*i.toUInt64))) r.globals
  let r := { r with globals, hGlob := by rw [size_foldl_set, r.hGlob], rG := g, rS := base }
  let r := r.unspill m
  let n := (r.lring.getD (slot r.rS) 0).toUInt8.toNat
  let r := r.restore m n
  { r with rO := r.rS, rL := min n g }

def unsaveCtx (r : Ring) (m : Mem) (sp : OrdSpecials) (addr : UInt64) :
    Ring × OrdSpecials × Arith.WareStatus :=
  let top := Sem.alignAddr .octa addr
  let ga := m.readBE .octa top
  let g := max 32 (ga.toNat / 2^56)
  let (sp, b) := saved.reverse.foldl (fun (sp, p) k =>
    (sp.set k (m.readBE .octa (p-8)), p-8)) (sp, top)
  let base := b - 8*(256-g).toUInt64
  (r.unsaveBody m g base, sp, Arith.WareStatus.ofUInt64Mod ga)

end Ring
end MMIXWare

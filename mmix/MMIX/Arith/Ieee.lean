import MMIX.Arith.IntArith

namespace MMIX.Arith
open ISA

inductive ActiveRound where
  | off | up | down | near
  deriving DecidableEq, Repr

def ActiveRound.code : ActiveRound → Nat
  | .near => 0
  | .off => 1
  | .up => 2
  | .down => 3

def ActiveRound.ofCode : Nat → ActiveRound
  | 0 => .near
  | 1 => .off
  | 2 => .up
  | _ + 3 => .down

@[simp] theorem ActiveRound.ofCode_code (r : ActiveRound) : ofCode r.code = r := by
  cases r <;> rfl

/-- Y = 0 selects rA. In rA the encoding for nearest is 0, in Y it is 4. -/
def ActiveRound.resolve (instMode : RoundMode) (cur : ActiveRound) : ActiveRound :=
  match instMode with
  | .current => cur
  | .off => .off
  | .up => .up
  | .down => .down
  | .near => .near

/-- Layer 1 arithmetic status (10 bits). Trip enables are unrepresentable. -/
structure ArithStatus where
  round  : ActiveRound := .near
  sticky : EventMask := .none
  deriving DecidableEq, Repr

/-- Layer 2 arithmetic status (18 bits). Values ≥ 2¹⁸ are unrepresentable. -/
structure WareStatus where
  round   : ActiveRound := .near
  enables : EventMask := .none
  sticky  : EventMask := .none
  deriving DecidableEq, Repr

def ArithStatus.toWare (st : ArithStatus) : WareStatus :=
  ⟨st.round, .none, st.sticky⟩

def ArithStatus.toUInt64 (st : ArithStatus) : UInt64 :=
  st.round.code.toUInt64 * 65536 + st.sticky.bits.toUInt64

def WareStatus.toUInt64 (st : WareStatus) : UInt64 :=
  st.round.code.toUInt64 * 65536 + st.enables.bits.toUInt64 * 256 + st.sticky.bits.toUInt64

/-- UNSAVE reads only the low 18 bits of the packed rG/rA octa. -/
def WareStatus.ofUInt64Mod (v : UInt64) : WareStatus :=
  let n := v.toNat % 0x40000
  ⟨ActiveRound.ofCode (n / 65536), ⟨((n / 256) % 256).toUInt8⟩, ⟨(n % 256).toUInt8⟩⟩

/-- PUT rejects reserved bits. -/
def WareStatus.ofUInt64? (v : UInt64) : Option WareStatus :=
  if v < 0x40000 then some (ofUInt64Mod v) else none

/-- Suppress exact underflow only among newly raised events. -/
def ArithStatus.logEvents (st : ArithStatus) (ev : EventMask) : ArithStatus :=
  { st with sticky := if ev.bits = 0 then st.sticky else
      let log := if ev.has .U && !ev.has .X then ev.erase .U else ev
      st.sticky.union log }

/-- The U enable is bit 2 of the enable byte (bit 10 of rA). -/
def WareStatus.logEventsNoTrip (st : WareStatus) (ev : EventMask) : WareStatus :=
  if ev.bits = 0 then st else
    let log := if ev.has .U && !ev.has .X && !st.enables.has .U then ev.erase .U else ev
    { st with sticky := st.sticky.union log }

@[simp] theorem ArithStatus.toUInt64_toWare (st : ArithStatus) :
    st.toWare.toUInt64 = st.toUInt64 := by
  simp [toWare, WareStatus.toUInt64, toUInt64, EventMask.none]

@[simp] theorem ArithStatus.logEvents_none (st : ArithStatus) : st.logEvents .none = st := rfl

@[simp] theorem ArithStatus.logEvents_toWare (st : ArithStatus) (ev : EventMask) :
    (st.logEvents ev).toWare = st.toWare.logEventsNoTrip ev := by
  simp only [logEvents, toWare, WareStatus.logEventsNoTrip,
    show EventMask.none.has .U = false by decide, Bool.not_false, Bool.and_true]
  split <;> rfl

namespace WareStatus

private theorem toNat_eq (st : WareStatus) :
    st.toUInt64.toNat = st.round.code * 65536 + st.enables.bits.toNat * 256 + st.sticky.bits.toNat := by
  have hr : st.round.code < 4 := by cases st.round <;> decide
  have he := st.enables.bits.toNat_lt
  have hs := st.sticky.bits.toNat_lt
  simp [toUInt64, Nat.toUInt64, UInt64.toNat_add, UInt64.toNat_mul]
  omega

@[simp] theorem toUInt64_lt (st : WareStatus) : st.toUInt64.toNat < 0x40000 := by
  have hr : st.round.code < 4 := by cases st.round <;> decide
  have he := st.enables.bits.toNat_lt
  have hs := st.sticky.bits.toNat_lt
  rw [toNat_eq]
  omega

@[simp] theorem ofUInt64Mod_toUInt64 (st : WareStatus) : ofUInt64Mod st.toUInt64 = st := by
  have he := st.enables.bits.toNat_lt
  have hs := st.sticky.bits.toNat_lt
  have eq := toNat_eq st
  have r : st.toUInt64.toNat / 65536 = st.round.code := by omega
  have e : st.toUInt64.toNat / 256 % 256 = st.enables.bits.toNat := by omega
  have s : st.toUInt64.toNat % 256 = st.sticky.bits.toNat := by omega
  simp only [ofUInt64Mod, Nat.mod_eq_of_lt st.toUInt64_lt, r, e, s,
    ActiveRound.ofCode_code, Nat.toUInt8_eq, UInt8.ofNat_toNat]

@[simp] theorem ofUInt64?_toUInt64 (st : WareStatus) : ofUInt64? st.toUInt64 = some st := by
  rw [ofUInt64?, ite_eq_left (UInt64.lt_iff_toNat_lt.mpr st.toUInt64_lt), ofUInt64Mod_toUInt64]

theorem toUInt64_ofUInt64? {v : UInt64} {st : WareStatus} (h : ofUInt64? v = some st) :
    st.toUInt64 = v := by
  unfold ofUInt64? at h
  split at h
  · rename_i hlt
    cases h
    have hv : v.toNat < 0x40000 := UInt64.lt_iff_toNat_lt.mp hlt
    have hr : v.toNat / 65536 < 4 := by omega
    have hcode : (ActiveRound.ofCode (v.toNat / 65536)).code = v.toNat / 65536 := by
      match v.toNat / 65536, hr with | 0, _ | 1, _ | 2, _ | 3, _ => rfl
    apply UInt64.toNat_inj.mp
    rw [toNat_eq]
    simp only [ofUInt64Mod, Nat.mod_eq_of_lt hv, hcode, Nat.toUInt8_eq, UInt8.toNat_ofNat']
    omega
  · cases h

@[simp] theorem ofUInt64Mod_add_high (g : Nat) (st : WareStatus) :
    ofUInt64Mod (g.toUInt64 * 2^56 + st.toUInt64) = st := by
  have low : (g.toUInt64 * 2^56 + st.toUInt64).toNat % 0x40000 = st.toUInt64.toNat := by
    have := st.toUInt64_lt
    rw [show (2^56 : UInt64) = 72057594037927936 by decide]
    simp [UInt64.toNat_mul, UInt64.toNat_add]
    omega
  simpa only [ofUInt64Mod, low, Nat.mod_eq_of_lt st.toUInt64_lt] using st.ofUInt64Mod_toUInt64

example : ((ofUInt64Mod 0x30040).logEventsNoTrip .U).toUInt64 = 0x30040 := by decide
example : ((ofUInt64Mod 0x30040).logEventsNoTrip (.union .U .X)).toUInt64 = 0x30045 := by decide
example : ((ofUInt64Mod 0x00004).logEventsNoTrip .V).toUInt64 = 0x00044 := by decide
example : ((ofUInt64Mod 0x00400).logEventsNoTrip .U).toUInt64 = 0x00404 := by decide

end WareStatus

def standardNaN : UInt64 := 0x7ff8000000000000

namespace Ieee

def infinity : UInt64 := 0x7ff0000000000000

def withSign (neg : Bool) (mag : UInt64) : UInt64 :=
  if neg then mag + 0x8000000000000000 else mag

/-- Keep the exponent field so subnormals share a lattice with the smallest
normal binade, as required by fepscomp. For finite x the absolute value is
exactly x.sig * 2^x.scale, including zero. -/
structure Parts where
  neg : Bool
  field : Nat
  frac : Nat

def unpack (x : UInt64) : Parts :=
  ⟨bit x 63, (x.toNat >>> 52) % 2048, x.toNat % 2^52⟩

namespace Parts
def isZero (x : Parts) : Bool := x.field == 0 && x.frac == 0
def isInf (x : Parts) : Bool := x.field == 2047 && x.frac == 0
def isNaN (x : Parts) : Bool := x.field == 2047 && x.frac != 0
def signaling (x : Parts) : Bool := x.isNaN && x.frac < 2^51
def sig (x : Parts) : Nat := if x.field = 0 then x.frac else 2^52 + x.frac
def scale (x : Parts) : Int := (max 1 x.field : Nat) - (1075 : Int)
def quiet (x : Parts) : UInt64 := withSign x.neg (standardNaN + (x.frac % 2^51).toUInt64)
end Parts

/-- MMIX-ARITH's usual NaN cases. Z wins even when only Y signals. -/
def propagate (y z : Parts) : ArithResult UInt64 :=
  ⟨if z.isNaN then z.quiet else y.quiet, if y.signaling || z.signaling then .I else .none⟩

def invalid (neg : Bool) : ArithResult UInt64 := ⟨withSign neg standardNaN, .I⟩

/-- Round n/d to a magnitude. The quotient parity resolves exact half cases. -/
def roundMag (mode : ActiveRound) (neg : Bool) (n d : Nat) : Nat :=
  let q := n / d
  let r := n % d
  let bump := match mode with
    | .off => false
    | .up => !neg && r != 0
    | .down => neg && r != 0
    | .near => 2*r > d || (2*r == d && q % 2 == 1)
  if bump then q + 1 else q

private def binade (n d : Nat) : Int :=
  let k := (n.log2 : Int) - d.log2
  if n <<< (-k).toNat < d <<< k.toNat then k - 1 else k

/-- Round (n/d) * 2^scale once, directly onto the target lattice. The
hidden bit adds into the exponent as in fpack, including on a carry.
MMIX-ARITH tests the high tetra of the rounded octa in fpack and
the entire rounded tetra in sfpack against 0x100000. Retirement
suppresses exact U when disabled. -/
private def packMag (bits bias tiny : Nat) (mode : ActiveRound) (neg : Bool)
    (n d : Nat) (scale : Int) : ArithResult Nat :=
  if n = 0 then ⟨0, .none⟩ else
  let e := max (1 - (bias : Int)) (binade n d + scale)
  let shift := scale - e + bits
  let a := n <<< shift.toNat
  let b := d <<< (-shift).toNat
  let mag := ((e + bias - 1).toNat <<< bits) + roundMag mode neg a b
  let inf := (2*bias + 1) <<< bits
  if mag ≥ inf then ⟨inf, .union .O .X⟩ else
  let ev := if a % b = 0 then EventMask.none else EventMask.X
  ⟨mag, if mag < tiny then ev.union .U else ev⟩

def pack64 (mode : ActiveRound) (neg : Bool) (n : Nat) (scale : Int)
    (d : Nat := 1) : ArithResult UInt64 :=
  let r := packMag 52 1023 (2^52) mode neg n d scale
  ⟨withSign neg r.val.toUInt64, r.events⟩

private def signed32 (neg : Bool) (mag : Nat) : UInt32 :=
  if neg then mag.toUInt32 + 0x80000000 else mag.toUInt32

def pack32 (mode : ActiveRound) (neg : Bool) (n : Nat) (scale : Int) : ArithResult UInt32 :=
  let r := packMag 23 127 0x100000 mode neg n 1 scale
  ⟨signed32 neg r.val, r.events⟩

end Ieee
open Ieee

/-- Widen exactly, including signaling NaNs. -/
def loadSF (t : UInt32) : UInt64 :=
  let neg := bit t.toUInt64 31
  let e := (t.toNat >>> 23) % 256
  let f := t.toNat % 2^23
  if e = 255 then withSign neg (infinity + (f <<< 29).toUInt64)
  else if e = 0 then (pack64 .off neg f (-149)).val
  else withSign neg (((e + 896) <<< 52) + (f <<< 29)).toUInt64

def storeSF (x : UInt64) (mode : ActiveRound) : ArithResult UInt32 :=
  let a := unpack x
  if a.isNaN then
    ⟨signed32 a.neg (0x7fc00000 + ((a.frac % 2^51) >>> 29)), if a.signaling then .I else .none⟩
  else if a.isInf then ⟨signed32 a.neg 0x7f800000, .none⟩
  else pack32 mode a.neg a.sig a.scale

-- Raw U on an exact short subnormal is invisible after no-trip retirement.
example : (storeSF 0x36a0000000000000 .near).events = .U := by decide
example : (storeSF 0x37e0000000000000 .near).events = .none := by decide

end MMIX.Arith

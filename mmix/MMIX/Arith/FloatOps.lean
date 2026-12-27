import MMIX.Arith.Ieee

namespace MMIX.Arith
open Ieee

private def signedMag (neg : Bool) (n : Nat) : Int :=
  if neg then -(n : Int) else n

/-- Exact signed coefficient on a common lattice. -/
private def atScale (x : Parts) (e : Int) : Int :=
  signedMag x.neg (x.sig <<< (x.scale - e).toNat)

def fadd (y z : UInt64) (mode : ActiveRound) : ArithResult UInt64 :=
  let a := unpack y
  let b := unpack z
  if a.isNaN || b.isNaN then propagate a b
  else if a.isInf && b.isInf && a.neg != b.neg then invalid b.neg
  else if a.isInf then ⟨y, .none⟩
  else if b.isInf then ⟨z, .none⟩
  else
    let e := min a.scale b.scale
    let sum := atScale a e + atScale b e
    let neg := if sum = 0 then (if a.neg == b.neg then a.neg else mode == .down)
               else decide (sum < 0)
    pack64 mode neg sum.natAbs e

def fsub (y z : UInt64) (mode : ActiveRound) : ArithResult UInt64 :=
  fadd y (if (unpack z).isNaN then z else z + 0x8000000000000000) mode

def fmul (y z : UInt64) (mode : ActiveRound) : ArithResult UInt64 :=
  let a := unpack y
  let b := unpack z
  let neg := a.neg != b.neg
  if a.isNaN || b.isNaN then propagate a b
  else if (a.isInf && b.isZero) || (a.isZero && b.isInf) then invalid neg
  else if a.isInf || b.isInf then ⟨withSign neg infinity, .none⟩
  else pack64 mode neg (a.sig * b.sig) (a.scale + b.scale)

def fdiv (y z : UInt64) (mode : ActiveRound) : ArithResult UInt64 :=
  let a := unpack y
  let b := unpack z
  let neg := a.neg != b.neg
  if a.isNaN || b.isNaN then propagate a b
  else if (a.isInf && b.isInf) || (a.isZero && b.isZero) then invalid neg
  else if a.isInf then ⟨withSign neg infinity, .none⟩
  else if b.isZero then ⟨withSign neg infinity, .Z⟩
  else if b.isInf then ⟨withSign neg 0, .none⟩
  else pack64 mode neg a.sig (a.scale - b.scale) b.sig

/-- Compute 53 significant bits and one guard bit by integer square root.
A nonzero residual supplies the sticky bit. Knuth tests the sign before
the NaN case, so even a negative quiet NaN yields negative standardNaN. -/
def fsqrt (z : UInt64) (mode : ActiveRound) : ArithResult UInt64 :=
  let a := unpack z
  if a.isZero then ⟨z, .none⟩
  else if a.neg then invalid true
  else if a.isNaN then propagate a a
  else if a.isInf then ⟨z, .none⟩
  else
    let e := (a.scale + a.sig.log2) / 2 - 53
    let n := a.sig <<< (a.scale - 2*e).toNat
    let q := n.sqrt
    pack64 mode false (2*q + if q*q = n then 0 else 1) (e - 1)

namespace Ieee

/-- One squaring per exponent bit. All residues are bounded by m. -/
private def pow2Mod (m : Nat) : Nat → Nat → Nat
  | 0, _ => 1 % m
  | fuel + 1, k =>
    let r := pow2Mod m fuel (k / 2)
    (r * r * 2^(k % 2)) % m

private theorem pow2Mod_spec (m fuel k : Nat) (h : k < 2^fuel) :
    pow2Mod m fuel k = 2^k % m := by
  induction fuel generalizing k with
  | zero =>
    have : k = 0 := by omega
    simp [this, pow2Mod]
  | succ fuel ih =>
    rw [Nat.pow_succ] at h
    have split : k / 2 + k / 2 + k % 2 = k := by omega
    rw [pow2Mod, ih (k/2) (by omega)]
    dsimp only
    rw [← Nat.mod_mul_mod _ (2^(k%2)) m, ← Nat.mul_mod, Nat.mod_mul_mod,
        ← Nat.pow_add, ← Nat.pow_add, split]

/-- Reduce n * 2^k modulo 2d. Division of this residue by d recovers
the low quotient bit, even for an exponent gap of thousands of bits. -/
def remEven (n k d : Nat) : Int :=
  let t := (n * pow2Mod (d*2) (k.log2 + 1) k) % (d*2)
  let r := t % d
  if 2*r > d || (2*r == d && t / d == 1) then (r : Int) - d else r

/-- The signed residual equals subtraction of the exact nearest multiple,
choosing the even quotient at a tie. No bound on the exponent is needed. -/
theorem remEven_spec (n k d : Nat) :
    remEven n k d = (↑(n * 2^k) : Int) - ↑(d * roundMag .near false (n * 2^k) d) := by
  simp only [remEven, pow2Mod_spec _ _ _ Nat.lt_log2_self, Nat.mul_mod_mod,
      Nat.mod_mul_right_mod, Nat.mod_mul_right_div_self]
  generalize n * 2^k = a
  have := Nat.div_add_mod a d
  simp only [roundMag]
  split
  · rw [Nat.mul_add, Nat.mul_one]
    omega
  · omega

end Ieee

def frem (y z : UInt64) : ArithResult UInt64 :=
  let a := unpack y
  let b := unpack z
  if a.isNaN || b.isNaN then propagate a b
  else if a.isInf || b.isZero then invalid a.neg
  else if a.isZero || b.isInf then ⟨y, .none⟩
  -- Here |y| < |z|/2. Keep the divisor at most 54 bits in the other
  -- branch, and still report exact tininess for a subnormal dividend.
  else if a.scale + 1 < b.scale then pack64 .off a.neg a.sig a.scale
  else
    let e := min a.scale b.scale
    let r := remEven a.sig (a.scale - e).toNat (b.sig <<< (b.scale - e).toNat)
    pack64 .off (a.neg != decide (r < 0)) r.natAbs e

private def integerize (a : Parts) (mode : ActiveRound) : Nat :=
  roundMag mode a.neg (a.sig <<< a.scale.toNat) (1 <<< (-a.scale).toNat)

/-- fintegerize discards fractional bits without setting X. -/
def fint (z : UInt64) (mode : ActiveRound) : ArithResult UInt64 :=
  let a := unpack z
  if a.isNaN then propagate a a
  else if a.isInf || a.scale ≥ 0 then ⟨z, .none⟩
  else pack64 .off a.neg (integerize a mode) 0

/-- fixit returns the original bits for all nonfinite operands, including
signaling NaNs. Finite results wrap, with W outside the signed range. -/
def fix (z : UInt64) (mode : ActiveRound) : ArithResult UInt64 :=
  let a := unpack z
  if a.isInf || a.isNaN then ⟨z, .I⟩
  else
    let n := integerize a mode
    let overflow := n > 2^63 || (n == 2^63 && !a.neg)
    ⟨if a.neg then -n.toUInt64 else n.toUInt64, if overflow then .W else .none⟩

def fixu (z : UInt64) (mode : ActiveRound) : ArithResult UInt64 :=
  let r := fix z mode
  ⟨r.val, r.events.erase .W⟩

private def floatit (z : UInt64) (mode : ActiveRound) (unsigned short : Bool) :
    ArithResult UInt64 :=
  let neg := !unsigned && bit z 63
  let n := (if neg then -z else z).toNat
  if short then
    let r := pack32 mode neg n 0
    ⟨loadSF r.val, r.events⟩
  else pack64 mode neg n 0

def flot (z : UInt64) (mode : ActiveRound) := floatit z mode false false
def flotu (z : UInt64) (mode : ActiveRound) := floatit z mode true false
def sflot (z : UInt64) (mode : ActiveRound) := floatit z mode false true
def sflotu (z : UInt64) (mode : ActiveRound) := floatit z mode true true

private def unordered (y z : UInt64) : Bool := (unpack y).isNaN || (unpack z).isNaN

private def equal (y z : UInt64) : Bool := decide (y = z) || ((unpack y).isZero && (unpack z).isZero)

def fcmp (y z : UInt64) : ArithResult UInt64 :=
  if unordered y z then ⟨0, .I⟩
  else if equal y z then ⟨0, .none⟩
  else if bit y 63 then ⟨if !bit z 63 || y > z then -1 else 1, .none⟩
  else ⟨if bit z 63 || y > z then 1 else -1, .none⟩

def «fun» (y z : UInt64) : ArithResult UInt64 :=
  ⟨if unordered y z then 1 else 0, .none⟩

def feql (y z : UInt64) : ArithResult UInt64 :=
  ⟨if !unordered y z && equal y z then 1 else 0, .none⟩

private def unorderedE (y z e : UInt64) : Bool :=
  let eps := unpack e
  eps.neg || eps.isNaN || unordered y z

/-- fepscomp on ordered inputs. Similarity uses the larger binade and
approximate equality the smaller. In units of the smaller lattice the
bound is ε * 2^(53 + gap) or ε * 2^53 respectively. Preserve Knuth's
raw exponent cutoff (ee < 968) even for unsubnormalized operands. -/
private def withinE (y z e : UInt64) (similar : Bool) : Bool :=
  let a := unpack y
  let b := unpack z
  let eps := unpack e
  if equal y z then true
  else if a.isInf && b.isInf then e ≥ 0x4000000000000000
  else if a.isInf || b.isInf then similar && e ≥ 0x3ff0000000000000
  else if !similar && (a.isZero || b.isZero) then false
  else if eps.isInf then true
  else
    let lo := min a.scale b.scale
    let hi := max a.scale b.scale
    let gap := hi - lo
    let adjust := if similar then 0 else gap
    -- MMIX-ARITH §53 sets o = 0 and oo = zf for d > 54. This drops
    -- the smaller fraction even on an opposite-sign boundary.
    let (delta, unit) := if gap > 54 then
        (if a.scale > b.scale then a.sig else b.sig, hi)
      else ((atScale a lo - atScale b lo).natAbs, lo)
    let shift := eps.scale + 53 + hi - unit - adjust
    eps.scale + eps.sig.log2 - adjust ≥ -54 &&
      delta <<< (-shift).toNat ≤ eps.sig <<< shift.toNat

def fcmpe (y z e : UInt64) : ArithResult UInt64 :=
  if unorderedE y z e then ⟨0, .I⟩
  else if withinE y z e true then ⟨0, .none⟩
  else fcmp y z

def fune (y z e : UInt64) : ArithResult UInt64 :=
  ⟨if unorderedE y z e then 1 else 0, .none⟩

def feqle (y z e : UInt64) : ArithResult UInt64 :=
  if unorderedE y z e then ⟨0, .I⟩
  else ⟨if withinE y z e false then 1 else 0, .none⟩

-- The second and third products lie exactly halfway between the largest
-- subnormal and the smallest normal. Only the rounded result determines U.
example : (fmul 0x0010000000000000 0x3fe0000000000000 .near).events = .U := by decide
example : (fmul 0x0010000000000000 0x3fefffffffffffff .near).events = .X := by decide
example : (fmul 0x0010000000000000 0x3fefffffffffffff .off).events = .union .U .X := by decide
example : (frem 1 0x7ff0000000000000).events = .none := by decide
example : (frem 1 0x3ff0000000000000).events = .U := by decide

end MMIX.Arith

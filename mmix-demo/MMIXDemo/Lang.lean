import MMIX

namespace MMIXDemo

inductive Bin where
  | add | sub | mul

def Bin.eval : Bin → UInt64 → UInt64 → UInt64
  | .add => (· + ·)
  | .sub => (· - ·)
  | .mul => (· * ·)

inductive Expr where
  | const (x : UInt64)
  | bin (op : Bin) (x y : Expr)
  | ifz (test yes no : Expr)

namespace Expr

def add := bin .add
def sub := bin .sub
def mul := bin .mul

def eval : Expr → UInt64
  | .const x => x
  | .bin op x y => op.eval x.eval y.eval
  | .ifz t x y => if t.eval = 0 then x.eval else y.eval

end Expr

inductive Program where
  | recSum (n : Nat) (seed : Expr)
  | tailSum (n : Nat)
  | expr (e : Expr)

def sum : Nat → UInt64
  | 0 => 0
  | n+1 => (n+1).toUInt64 + sum n

def Program.eval : Program → UInt64
  | .recSum n seed => sum n + seed.eval
  | .tailSum n => sum n
  | .expr e => e.eval

/-- A nonempty decimal numeral, including for zero. Twenty places suffice for an octa. -/
def digits : Nat → Nat → List UInt64
  | 0, _ => []
  | k+1, n =>
    let d := (n % 10).toUInt64 + 48
    if n / 10 = 0 then [d] else digits k (n / 10) ++ [d]

def expectedStdout (p : Program) := (digits 20 p.eval.toNat ++ [10]).map UInt64.toUInt8
def expectedExit (_p : Program) : UInt64 := 0

def demoDeepRec := Program.recSum 120 (.const 0)
def demoTailLoop := Program.tailSum 100
def demoExpr := Program.expr
  (.ifz (.sub (.const 77) (.const 77))
    (.add (.mul (.const 0x8000000000000001) (.const 3)) (.const 39)) (.const 0))

end MMIXDemo

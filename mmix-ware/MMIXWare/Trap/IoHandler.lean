import MMIX.Sem.Syscall
import MMIXWare.Machine.WareState

namespace MMIXWare
open MMIX Logic Sem

def reply (s : WareState) (cost : Cost) (result : Int64) : Completion WareState :=
  let v := result.toUInt64
  ⟨{ s with ordSp := s.ordSp.set .rBB v, ring := s.ring.writeReg ⟨255⟩ v }, cost⟩

def receive (s : WareState) (cost : Cost) (a : UInt64) (n : Nat)
    (bytes : List UInt8) (v : Int64) : Completion WareState :=
  reply { s with mem := s.mem.writeBytes a (bytes.take n) } cost v

def paired (s : WareState) (b : UInt64)
    (k : UInt64 → UInt64 → Boundary WareState) : Boundary WareState :=
  match argPair s.mem b with
  | some (a, n) => k a n
  | none => .fault (.invalidAccess b) s

/-- MMIX-IO print_trip_warning writes directly to handle 2. -/
def tripWarning (vector pc : UInt64) : List UInt8 :=
  let names := ["TRIP", "integer divide check", "integer overflow", "float-to-fix overflow",
    "invalid floating point operation", "floating point overflow", "floating point underflow",
    "floating point division by zero", "floating point inexact"]
  let name := names[vector.toNat / 16]?.getD ""
  let digits := (List.range 16).reverse.map fun i =>
    let d := (pc.toNat >>> (4*i)) % 16
    (if d < 10 then 48+d else 87+d).toUInt8
  ("Warning: " ++ name ++ " at location ").toUTF8.data.toList ++ digits ++ [10]

def wareSyscallAlgebra : SyscallAlgebra WareState where
  readReg255 s := s.ring.readReg ⟨255⟩
  setHaltBB s v := { s with ordSp := s.ordSp.set .rBB v }
  haltWarning s loc cost :=
    .io (.fwrite 2 (tripWarning loc (s.ordSp.get .rW - 4))) (fun _ => ⟨s, cost⟩)
  reply := reply
  receive := receive
  readPair := paired
  checkBuf s user a n k :=
    if bufferValid user a n then k else .fault (.invalidAccess a) s
  readBuf s := readBounded s.mem userLimit
  scanStr s w p errAddr :=
    scanBounded s s.mem userLimit (.fault (.invalidAccess errAddr) s) w p errAddr

def invokeWith (s : WareState) (cost : Cost) (call : Syscall) (loc : UInt64)
    (fd : UInt8) (b : UInt64) : Boundary WareState :=
  invokeSyscall wareSyscallAlgebra s cost call loc fd b

def invoke (s : WareState) (cost : Cost) (call : Syscall) (loc : UInt64) (fd : UInt8) :=
  invokeWith s cost call loc fd (s.ring.readReg ⟨255⟩)

def handleTrap (s : WareState) (call : Syscall) (fd : UInt8)
    (loc nextPC tripY tripZ : UInt64) (cost : Cost) : Boundary WareState :=
  let sp := trapSpecials s.ordSp call fd nextPC tripY tripZ
  invoke { s with pc := nextPC, ordSp := sp } cost call loc fd

end MMIXWare

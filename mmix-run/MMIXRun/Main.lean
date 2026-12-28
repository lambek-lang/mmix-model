import MMIXRun
import Lean.Data.Json

namespace MMIXRun
open MMIX MMIXWare Lean

structure Options where
  stats : Bool := false
  dump : Bool := false
  limit : Option Nat := none
  inputFile : Option String := none
  memRanges : List (UInt64 × UInt64) := []

private def hexDigit? (c : Char) : Option Nat :=
  if '0' ≤ c ∧ c ≤ '9' then some (c.toNat - '0'.toNat)
  else if 'a' ≤ c ∧ c ≤ 'f' then some (c.toNat - 'a'.toNat + 10)
  else if 'A' ≤ c ∧ c ≤ 'F' then some (c.toNat - 'A'.toNat + 10)
  else none

private def parseHex64? (s : String) : Option UInt64 := do
  let cs := match s.toList with
    | '0' :: 'x' :: rest | '0' :: 'X' :: rest | '#' :: rest => rest
    | rest => rest
  if cs.isEmpty then none
  else
    let acc ← cs.foldlM (fun a c => do
      let d ← hexDigit? c
      some (a * 16 + d)) 0
    if acc < 2 ^ 64 then some (UInt64.ofNat acc) else none

private def parseMemRange? (s : String) : Option (UInt64 × UInt64) := do
  match s.splitOn ".." with
  | [loStr, hiStr] =>
    let lo ← parseHex64? loStr
    let hi ← parseHex64? hiStr
    if lo ≤ hi then some (lo, hi) else none
  | _ => none

private def hex16 (v : UInt64) : String :=
  (String.ofList (Nat.toDigits 16 v.toNat |>.leftpad 16 '0')).toLower

private def parseOptions (opts : Options) : List String → Option (Options × List String)
  | "--stats" :: rest => parseOptions { opts with stats := true } rest
  | "--dump-json" :: rest => parseOptions { opts with dump := true } rest
  | "--stdin-file" :: path :: rest => parseOptions { opts with inputFile := some path } rest
  | "--dump-mem" :: spec :: rest => do
    let r ← parseMemRange? spec
    parseOptions { opts with memRanges := opts.memRanges ++ [r] } rest
  | "--max-steps" :: n :: rest => do
    parseOptions { opts with limit := some (← n.toNat?) } rest
  | path :: args => if path.startsWith "--" then none else some (opts, path :: args)
  | [] => none

private def dumpMemOctas (m : Mem) (ranges : List (UInt64 × UInt64)) : List (String × Json) :=
  ranges.foldr (fun (lo, hi) acc =>
    let base := Sem.alignAddr .octa lo
    let top := Sem.alignAddr .octa hi
    let count := if top < base then 0 else ((top.toNat - base.toNat) / 8) + 1
    let rec go (i : Nat) (entries : List (String × Json)) : List (String × Json) :=
      match i with
      | 0 => entries
      | k + 1 =>
        let addr := base + UInt64.ofNat (k * 8)
        let val := m.readBE .octa addr
        go k ((hex16 addr, toJson (hex16 val)) :: entries)
    go count acc) []

private def dumpState (opts : Options) (s : WareState) (pc code : UInt64) (n : Nat) (c : Cost) : Json :=
  let regs := (List.range 256).filterMap fun i =>
    let v := s.ring.readReg ⟨i.toUInt8⟩
    if v == 0 then none else some (toString i, toJson v.toNat)
  let sp := fun k => toJson (s.ordSp.get k).toNat
  let baseFields : List (String × Json) := [
    ("exit_code", toJson code.toNat), ("halt_pc", toJson pc.toNat),
    ("instructions", toJson n), ("upsilon", toJson c.υ), ("mu", toJson c.μ),
    ("rG", toJson s.ring.rG), ("rL", toJson s.ring.rL), ("rA", toJson s.rA.toUInt64.toNat),
    ("rH", sp .rH), ("rR", sp .rR), ("rD", sp .rD), ("rJ", sp .rJ),
    ("rM", sp .rM), ("rP", sp .rP), ("rO", toJson s.ring.rO.toNat),
    ("rS", toJson s.ring.rS.toNat), ("rI", toJson s.wareSp.rI.toNat),
    ("rU", toJson s.wareSp.rU.toNat), ("registers", Json.mkObj regs)]
  let fields :=
    if opts.memRanges.isEmpty then baseFields
    else baseFields ++ [("memory", Json.mkObj (dumpMemOctas s.mem opts.memRanges))]
  Json.mkObj fields

private def run (opts : Options) (initial : WareState) : IO UInt32 := do
  let host ← newHost
  -- Same stream substitution as mmix -f. Native stdin uses stdin_chr.
  if let some path := opts.inputFile then
    if (← hostIo host (.fopen 0 path.toUTF8.data.toList 0)) != 0 then
      IO.eprintln s!"cannot open input file {path}"
      return 2
  let mut s := initial
  let mut cost : Cost := 0
  let mut n := 0
  let mut good := 0
  let mut bad := 0
  repeat
    if opts.limit == some n then
      IO.eprintln s!"step limit reached at {s.pc}"
      return 124
    n := n+1
    let pc := s.loc
    match wareStep s with
    | .next t c =>
      if opts.stats then
        -- Only B* and PB* contribute guesses. The cost table already
        -- determined whether the prediction incurred a penalty.
        let isBranch := fun byte => match ISA.classifyOp ⟨byte⟩ with
          | .branch .. => true
          | .trap | .fp .. | .round .. | .flot .. | .alu .. | .neg .. | .select ..
          | .load .. | .store .. | .mem .. | .range .. | .go .. | .pushgo .. | .wyde ..
          | .jmp .. | .pushj .. | .geta .. | .put .. | .pop | .resume | .save | .unsave
          | .sync | .swym | .get | .trip => false
        let branch := match s.pending with
          | none => isBranch (s.mem.get (Sem.alignAddr .tetra pc))
          | some inj => match inj.kind with
            | .again => isBranch (ISA.hi32 inj.raw)
            | .continue_ .. | .set .. => false
        if branch then
          if c.υ == 1 then good := good+1 else bad := bad+1
      s := t
      cost := cost + c
    | .io q k =>
      let answer ← try hostIo host q catch e =>
        IO.eprintln s!"Panic: {e}!"
        return 254
      let res := k answer
      s := res.state
      cost := cost + res.cost
    | .halt code t c =>
      cost := cost + c
      if opts.stats then
        let count := fun (x : Nat) (name : String) => s!"{x} {name}{if x == 1 then "" else "s"}"
        let guesses := if good == 1 then "guess" else "guesses"
        let report := s!"  {count n "instruction"}, {count cost.μ "mem"}, {count cost.υ "oop"}"
        IO.eprintln s!"{report}; {good} good {guesses}, {bad} bad"
        let addr := String.ofList (Nat.toDigits 16 pc.toNat |>.leftpad 16 '0')
        IO.eprintln s!"  (halted at location #{addr.toLower})"
        IO.eprintln s!"  exit_code={code}"
      if opts.dump then IO.eprintln (dumpState opts t pc code n cost).compress
      return code.toUInt32
    | .fault e _ =>
      IO.eprintln s!"fault at {pc}: {repr e}"
      return 125
    | .unsupported e =>
      IO.eprintln s!"unsupported at {pc}: {repr e}"
      return 126
  return 125

def cli (args : List String) : IO UInt32 := do
  let some (opts, path :: rest) := parseOptions {} args | do
    IO.eprintln "usage: mmix-run [--stats] [--dump-json] [--dump-mem LO..HI] [--max-steps N] [--stdin-file PATH] prog.mmo [args...]"
    return 2
  match loadBytes (← IO.FS.readBinFile path) ⟨(path :: rest).map String.toUTF8⟩ with
  | .error e => IO.eprintln s!"load error: {repr e}"; return 2
  | .ok s => run opts s

end MMIXRun

def main := MMIXRun.cli

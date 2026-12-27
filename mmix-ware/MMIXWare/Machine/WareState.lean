import MMIXWare.Machine.Ring
import MMIXWare.Machine.Pending

namespace MMIXWare
open MMIX ISA

structure WareSpecials where
  rC : UInt64 := 0
  -- Version 1.0.1 and the ABSTIME of the pinned simulator binary.
  rN : UInt64 := 0x010001006b31316a
  rI : UInt64 := 0
  rT : UInt64 := 0x8000000500000000
  rTT : UInt64 := 0x8000000600000000
  rK : UInt64 := 0xffffffffffffffff
  rQ : UInt64 := 0
  rU : UInt64 := 0
  rV : UInt64 := 0x369c200400000000

structure WareState where
  pc : UInt64
  ring : Ring
  ordSp : OrdSpecials := {}
  rA : Arith.WareStatus := {}
  wareSp : WareSpecials := {}
  mem : Mem
  -- MMIX-SIM updates cur_round on PUT rA only. UNSAVE restores the
  -- visible rA without changing the mode used by MMIX-ARITH.
  curRound : Arith.ActiveRound := .near
  pending : Option Injected := none

def WareState.readWareSp (s : WareState) : WareSpecial → UInt64
  | .rO => s.ring.rO
  | .rS => s.ring.rS
  | .rC => s.wareSp.rC
  | .rN => s.wareSp.rN
  | .rI => s.wareSp.rI
  | .rT => s.wareSp.rT
  | .rTT => s.wareSp.rTT
  | .rK => s.wareSp.rK
  | .rQ => s.wareSp.rQ
  | .rU => s.wareSp.rU
  | .rV => s.wareSp.rV

end MMIXWare

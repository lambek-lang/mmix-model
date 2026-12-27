import MMIXWare.Mmo.Parse
import MMIXWare.Machine.WareState

namespace MMIXWare
open MMIX

def poolBase : UInt64 := 0x4000000000000000

def putArgs (m : Mem) (ptr str : UInt64) : List ByteArray → Except LoadError Mem
  | [] => .ok (m.writeBE .octa poolBase str)
  | arg :: args =>
    let size := 8 * (1 + arg.size / 8)
    if str.toNat + size > stackBase.toNat then .error .argumentOverflow
    else
      -- MMIX-SIM copies strlen bytes. The next byte and the final
      -- pointer are zero in the initially empty pool.
      let m := (m.writeBE .octa ptr str).writeBytes str arg.data.toList
      putArgs m (ptr+8) (str+size.toUInt64) args

/-- Construct the actual bootstrap frame, including the memory that
remains observable after the uncharged UNSAVE. -/
def loadImage (img : MmoImage) (args : LaunchArgs) : Except LoadError WareState := do
  let argc := args.argv.length
  if argc ≥ 2^32 then throw .argumentOverflow
  let m := img.mem.writeBE .tetra (stackBase+4) argc.toUInt64
  let m := m.writeBE .octa (stackBase+8) (poolBase+8)
  let m := m.writeBE .tetra (stackBase+20) 2
  let m := (List.range (256-img.rG.val)).foldl (fun m i =>
    m.writeBE .octa (stackBase+24+8*i.toUInt64) (img.globals.getD (img.rG.val+i) 0)) m
  let top := stackBase+24+8*(256-img.rG.val+12).toUInt64
  let m := m.writeBE .tetra top (img.rG.val.toUInt64 * 2^24)
  let m ← putArgs m (poolBase+8) (poolBase+8*(argc+2).toUInt64) args.argv
  let pc := if m.readBE .tetra 0xf0 = 0 then img.main else 0xf0
  let (ring, ordSp, rA) := Ring.unsaveCtx {} m {} top
  return { pc, mem := m, ring, ordSp, rA }

def loadBytes (bytes : ByteArray) (args : LaunchArgs) : Except LoadError WareState := do
  match parseObject bytes >>= resolveObject with
  | .error e => throw (.object e)
  | .ok img => loadImage img args

end MMIXWare

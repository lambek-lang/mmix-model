import MMIX.Base.Patched
import MMIX.Sem.Lifecycle

namespace MMIXWare

inductive MmoError where
  | truncated
  | badPreamble
  | badDirective (word : UInt32)
  | badFile (index : UInt8)
  | badLine
  | badPostamble
  | badSymbols
  deriving Repr

inductive LoadError where
  | object (reason : MmoError)
  | argumentOverflow
  deriving Repr

inductive MmoRecord where
  | tetra (word : UInt32)
  | lop_quote (word : UInt32)
  | lop_loc (addr : UInt64)
  | lop_skip (delta : UInt16)
  | lop_fixo (addr : UInt64)
  | lop_fixr (delta : UInt16)
  | lop_fixrx (width : UInt8) (raw : UInt32)
  | lop_file (index : UInt8) (name : Array UInt32)
  | lop_line (line : UInt16)
  | lop_spec (kind : UInt16)
  | lop_pre (info : Array UInt32)
  | lop_post (g : UInt8) (values : Array UInt64)
  | lop_stab (symbols : Array UInt32)
  | lop_end (size : UInt16)

structure MmoObject where
  records : List MmoRecord

/-- The entry address is the last global, as in the object file. -/
structure MmoImage where
  mem : MMIX.Mem
  rG : Fin 256
  hG_lo : 32 ≤ rG.val
  globals : Array UInt64
  hGlob : globals.size = 256

def MmoImage.main (img : MmoImage) : UInt64 := img.globals.getD 255 0

/-- Raw argument bytes, including the program path at index zero. -/
structure LaunchArgs where
  argv : List ByteArray

end MMIXWare

import MMIX.Logic.World

namespace MMIXRun
open MMIX.Logic

@[extern "mmrun_open"] private opaque openFile (fd : UInt8) (name : @& ByteArray) (mode : UInt64) : IO Int64
@[extern "mmrun_close"] private opaque closeFile (fd : UInt8) : IO Int64
@[extern "mmrun_seek"] private opaque seekFile (fd : UInt8) (offset : Int64) : IO Int64
@[extern "mmrun_tell"] private opaque tellFile (fd : UInt8) : IO Int64
@[extern "mmrun_write"] private opaque writeChunk (fd : UInt8) (bytes : @& ByteArray) (flush : Bool) : IO Int64
@[extern "mmrun_read"] private opaque readChunk (fd : UInt8) (n : UInt32) (width : UInt8) : IO (Option ByteArray)

abbrev Host := IO.Ref (Array UInt8)

def newHost : IO Host := IO.mkRef (#[1,2,2] ++ Array.replicate 253 0)

/-- For w+b the first read disables writing, or vice versa, until Fseek. -/
private def permit (h : Host) (fd bit : UInt8) : IO Bool := do
  let mode := (← h.get)[fd.toNat]!
  if mode &&& bit == 0 then return false
  if mode &&& 8 != 0 then
    h.modify fun a => a.set! fd.toNat (if bit == 4 then 15 else 12 + bit)
  return true

private def write (h : Host) (fd : UInt8) (bs : List UInt8) (width : Nat) : IO Int64 := do
  let size := bs.length
  let failure := fun n : Nat => if width == 0 then -n.toInt64 else (-1 : Int64)
  unless ← permit h fd 2 do return failure size
  let data : ByteArray := ⟨bs.toArray⟩
  for i in [:size/256+1] do
    let start := i*256
    let stop := min size (start+256)
    if (← writeChunk fd (data.extract start stop) (width == 0 || stop-start < 256)) != 0 then
      return failure (size-stop)
    if width == 0 && stop == size then return 0
  return (size/width).toInt64

private def readLine (h : Host) (fd : UInt8) (size : UInt64) (width : Nat) :
    IO (ByteArray × Int64) := do
  if size == 0 || !(← permit h fd 1) then return (ByteArray.empty, -1)
  let mut data := ByteArray.empty
  let mut left := size.toNat - 1
  let mut result : Int64 := 0
  let chunk := 255 / width
  for _ in [:left/chunk+1] do
    let count := min chunk left
    let some bs ← readChunk fd count.toUInt32 width.toUInt8
      | result := -1; break
    data := data ++ bs
    let n := bs.size / width
    result := result + n.toInt64
    left := left - n
    if n < count || left == 0 then break
    if bs[bs.size-1]! == 10 && (width == 1 || bs[bs.size-2]! == 0) then break
  if result == -1 && data.isEmpty then return (data, result)
  return (data ++ ⟨Array.replicate width 0⟩, result)

def hostIo (h : Host) : (q : IoReq) → IO q.Reply
  | .fopen fd name mode => do
    let result ← openFile fd ⟨name.toArray⟩ mode
    let flags : UInt8 := if result == 0 then #[1,2,5,6,15][mode.toNat]! else 0
    h.modify fun a => a.set! fd.toNat flags
    return result
  | .fclose fd => do
    if (← h.get)[fd.toNat]! == 0 then return -1
    let result ← closeFile fd
    h.modify fun a => a.set! fd.toNat 0
    return result
  | .fread fd size => do
    if !(← permit h fd 1) || size > 0xffffffff then return ([], -1-size.toInt64)
    let some bs ← readChunk fd size.toUInt32 0 | return ([], -1-size.toInt64)
    return (bs.data.toList, bs.size.toInt64-size.toInt64)
  | .fgets fd size => do
    let (bs, v) ← readLine h fd size 1
    return (bs.data.toList, v)
  | .fgetws fd size => do
    let (bs, v) ← readLine h fd size 2
    let ws := (List.range (bs.size/2)).map fun i =>
      bs[2*i]!.toUInt16 * 256 + bs[2*i+1]!.toUInt16
    return (ws, v)
  | .fwrite fd bs => write h fd bs 0
  | .fputs fd bs => write h fd bs 1
  | .fputws fd ws => write h fd (ws.flatMap fun (w : UInt16) => [(w >>> 8).toUInt8, w.toUInt8]) 2
  | .fseek fd offset => do
    if ← permit h fd 4 then seekFile fd offset else return -1
  | .ftell fd => do
    if (← h.get)[fd.toNat]! &&& 4 != 0 then tellFile fd else return -1

end MMIXRun

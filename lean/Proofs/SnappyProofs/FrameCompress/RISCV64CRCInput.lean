import SnappyProofs.FrameCompress.RISCV64CRCCode

noncomputable section

set_option maxRecDepth 18000
set_option maxHeartbeats 10000000

namespace Snappy.FrameCompress.RISCV64
open LeanRV64D LeanRV64D.Functions SnappyProofs.RISCV64Scalar
open Snappy.Compress.RISCV64
open Snappy.ReadLength.RISCV64 (Region containsOffset separatedPoint)
open Snappy.GetUncompressedLength.RISCV64 (byteOffsetNat containedAt)
open Snappy.Crc32c.RISCV64 (CallInput DataPolicy LoadGrant StoreGrant)
open SnappyProofs.ARM64Memory

def chunkBytes (p : Placement) (position count : Nat) : ByteArray :=
  ((p.bytes.drop position).take count).toByteArray

def chunkAddress (p : Placement) (position : Nat) : Addr :=
  p.payload.base + BitVec.ofNat 64 position

theorem chunkBytes_size {p : Placement} {position count : Nat} (fit : position + count ≤ p.bytes.length) :
    (chunkBytes p position count).size = count := by
  simp only [chunkBytes, List.size_toByteArray, List.length_take, List.length_drop]
  omega

theorem input_geometric {start : Invocation} {raw : Encoder.Image} (entry : Entry raw start) :
    start.place.payload.valid ∧ start.place.payload.base.toNat + start.place.payload.size ≤ 2 ^ 56 := by
  have info := entry.inputGeometric
  have limit := entry.native start.place.input (by simp)
  unfold NativeExtent at limit
  have base : start.place.payload.base.toNat = start.place.input.base.toNat + start.place.offset := by
    change (start.place.input.base + BitVec.ofNat 64 start.place.offset).toNat = _
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : start.place.offset < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega)]
  change start.place.payload.base.toNat + start.place.bytes.length ≤ 2 ^ 64 ∧
    start.place.payload.base.toNat + start.place.bytes.length ≤ 2 ^ 56
  rw [base]
  omega

theorem loadPayload {start : Invocation} {raw : Encoder.Image} (entry : Entry raw start)
    {position count i : Nat} (fit : position + count ≤ start.place.bytes.length) (inside : i < count) :
    start.place.payload.contains (chunkAddress start.place position + BitVec.ofNat 64 i) 1 := by
  rw [chunkAddress, BitVec.add_assoc, BitVec.ofNat_add_ofNat]
  exact containsOffset (input_geometric entry).1 (by change position + i + 1 ≤ start.place.bytes.length; omega) (by decide)

theorem inputByte {start : Invocation} {raw : Encoder.Image} (entry : Entry raw start)
    (cur : Cursor start) {i : Nat} {byte : UInt8} (found : start.place.bytes[i]? = some byte) :
    cur.memory.read8 (start.place.payload.base + BitVec.ofNat 64 i) = byte.toBitVec := by
  have hi : i < start.place.bytes.length := (List.getElem?_eq_some_iff.mp found).1
  have space := entry.inputGeometric
  have valid := entry.valid start.place.input (by simp)
  have here : start.place.input.contains (start.place.payload.base + BitVec.ofNat 64 i) 1 := by
    change start.place.input.contains (start.place.input.base + BitVec.ofNat 64 start.place.offset + BitVec.ofNat 64 i) 1
    rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat]
    exact containsOffset valid (by omega) (by decide)
  simp only [Arm64.Memory.read8, cur.cells _ (fun writes => (entry.fixed _ writes).1 here)]
  exact entry.payload i byte found

private theorem Payload.fromRead (mem : Memory) (addr : Addr) (bytes : List UInt8)
    (source : ∀ i b, bytes[i]? = some b → mem.read8 (addr + BitVec.ofNat 64 i) = b.toBitVec) :
    Snappy.Crc32c.RISCV64.Payload mem addr bytes := by
  induction bytes generalizing addr with
  | nil => trivial
  | cons byte rest ih =>
    refine ⟨?_, ih (addr + 1#64) ?_⟩
    · have first := source 0 byte rfl
      simpa only [BitVec.ofNat_eq_ofNat, BitVec.add_zero] using first
    · intro i b found
      have addr' : addr + 1#64 + BitVec.ofNat 64 i = addr + BitVec.ofNat 64 (i + 1) := by
        rw [BitVec.ofNat_add, BitVec.add_assoc, BitVec.add_comm (1#64)]
      rw [addr']
      exact source (i + 1) b found

structure CRCReady (start : Invocation) (cur : Cursor start) (position width : Nat) : Prop where
  pc : cur.cpu.pc = crcBase start.place.code
  link : cur.cpu.reg 1 = start.place.code + 160#64
  descriptor : cur.cpu.reg 10 = start.place.stackAt 80
  output : cur.cpu.reg 11 = start.place.stackAt 96
  source : cur.memory.read64 (start.place.stackAt 80) = chunkAddress start.place position
  count : (cur.memory.read64 (start.place.stackAt 88)).toNat = width
  fits : position + width ≤ start.place.bytes.length

theorem crcPayload {start : Invocation} {raw : Encoder.Image} (entry : Entry raw start)
    {cur : Cursor start} {position width : Nat} :
    Snappy.Crc32c.RISCV64.Payload cur.memory (chunkAddress start.place position)
      (chunkBytes start.place position width).data.toList := by
  apply Payload.fromRead
  intro i byte found
  have eq : (chunkBytes start.place position width).data.toList = (start.place.bytes.drop position).take width := by
    simp [chunkBytes]
  rw [eq] at found
  have size : i < width := by
    have index := (List.getElem?_eq_some_iff.mp found).1
    simp only [List.length_take] at index
    omega
  rw [List.getElem?_take_of_lt size, List.getElem?_drop] at found
  rw [chunkAddress, BitVec.add_assoc, BitVec.ofNat_add_ofNat]
  apply inputByte entry cur
  exact found

end Snappy.FrameCompress.RISCV64

import SnappyProofs.FrameCompress.ARM64Span
import SnappyProofs.FrameCompress.ARM64Callees

namespace Snappy.FrameCompress.ARM64

open Arm64
open Snappy.UncompressBlock.ARM64 (Access)

namespace Checksum

open Snappy.Crc32c.ARM64 (CallInput CallResult Event Payload CodeOutputDisjoint TableOutputDisjoint)

def trace : List Event → List Access
  | [] => []
  | event :: rest =>
    ⟨.fetch, event.pc, 4⟩ :: event.reads.map (fun r => ⟨.read, r.addr, r.size⟩) ++
      event.writes.map (fun w => ⟨.write, w.addr, w.size⟩) ++ trace rest

structure Grants (base : Addr) (before ready : State) (bytes : ByteArray) : Prop where
  image : Snappy.Crc32c.ARM64.ImageLoaded (crcBase base) ready.mem
  descriptor : ready.mem.canRead (spanAt before) 8 = true
  size : ready.mem.canRead (spanAt before + 8#64) 8 = true
  count : bytes.size = (before.readReg64 .x25).toNat
  noWrap : (before.readReg64 .x19 + before.readReg64 .x23).toNat + bytes.size < 2 ^ 64
  payload : Payload ready.mem (before.readReg64 .x19 + before.readReg64 .x23) bytes.data.toList
  writable : ready.mem.canWrite (checksumAt before) 8 = true
  privateCode : CodeOutputDisjoint (crcBase base) (checksumAt before)
  privateTable : TableOutputDisjoint (crcBase base) (checksumAt before)

theorem callee_input {base : Addr} {before ready : State} {bytes : ByteArray}
    (prepared : CrcPrepared base before ready) (live : before.status = .Running)
    (grants : Grants base before ready bytes) : CallInput ready bytes := by
  refine ⟨?_, prepared.live.trans live, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [prepared.pc]
    exact grants.image
  · simpa only [Snappy.Crc32c.ARM64.descriptor, prepared.span] using grants.descriptor
  · simpa only [Snappy.Crc32c.ARM64.descriptor, prepared.span] using grants.size
  · simpa only [Snappy.Crc32c.ARM64.count, Snappy.Crc32c.ARM64.descriptor, prepared.span,
      prepared.size] using grants.count
  · simpa only [Snappy.Crc32c.ARM64.cursor, Snappy.Crc32c.ARM64.descriptor, prepared.span,
      prepared.pointer] using grants.noWrap
  · simpa only [Snappy.Crc32c.ARM64.cursor, Snappy.Crc32c.ARM64.descriptor, prepared.span,
      prepared.pointer] using grants.payload
  · simpa only [Snappy.Crc32c.ARM64.output, prepared.output] using grants.writable
  · simpa only [Snappy.Crc32c.ARM64.output, prepared.output, prepared.pc] using grants.privateCode
  · simpa only [Snappy.Crc32c.ARM64.output, prepared.output, prepared.pc] using grants.privateTable

theorem invoke {base : Addr} {before ready : State} {bytes : ByteArray}
    (prepared : CrcPrepared base before ready) (live : before.status = .Running)
    (grants : Grants base before ready bytes) :
    ∃ complete events, Steps (program base) ready complete ∧ CallResult ready complete bytes events ∧
      complete.pc = base + 196#64 ∧ complete.sp = before.sp ∧
      complete.mem = ready.mem.write64 (checksumAt before)
        ((EthLib.Networking.Snappy.maskedCrc bytes).toBitVec.setWidth 64) := by
  obtain ⟨complete, events, result⟩ := Snappy.Crc32c.ARM64.call (callee_input prepared live grants)
  refine ⟨complete, events, ?_, result, result.link.trans prepared.link, result.sp.trans prepared.stack, ?_⟩
  · have ran := result.ran
    rw [prepared.pc] at ran
    exact crc_steps ran
  · simpa only [Snappy.Crc32c.ARM64.output, prepared.output] using result.mem

end Checksum
end Snappy.FrameCompress.ARM64

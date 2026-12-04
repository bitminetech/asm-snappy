import SnappyProofs.FrameUncompress.RISCV64CrcReady
import SnappyProofs.Crc32c.RISCV64Footprint

noncomputable section

namespace Snappy.FrameUncompress.RISCV64

open SnappyProofs.RISCV64Scalar
open Snappy.ReadLength.RISCV64 (Event)
open Snappy.Crc32c.RISCV64 (setupEvents loopEvents suffixEvents payloadStart schedule)

private def crcScheduleCPU (p : Placement) : CPU :=
  ⟨crcBase p.code, fun r => if r = 10 then stackSlot p 12 else stackSlot p 10⟩

def crcSchedule (p : Placement) (offset : Nat) (bytes : ByteArray) : List Event :=
  (setupEvents (crcScheduleCPU p) ++
    (loopEvents (crcBase p.code) (p.output + BitVec.ofNat 64 offset) 0xffffffff#32 bytes.data.toList ++
      suffixEvents (crcBase p.code) (stackSlot p 10))).map checksumObserved

theorem crcScheduleExact {start : Invocation} {cursor : Cursor start} {offset : Nat} {bytes : ByteArray}
    (ready : CrcReady start cursor offset bytes) :
    (schedule cursor.memory cursor.cpu bytes).map checksumObserved = crcSchedule start.place offset bytes := by
  rw [schedule, crcSchedule, payloadStart, ready.descriptor, ready.pointer, ready.pc, ready.output]
  congr 2
  unfold setupEvents
  rw [ready.pc, ready.descriptor]
  rfl

theorem crcScheduleLength (p : Placement) (offset : Nat) (bytes : ByteArray) :
    (crcSchedule p offset bytes).length = 11 * bytes.size + 22 := by
  have loopLen (payload : List UInt8) (cursor : Addr) (acc : BitVec 32) :
      (loopEvents (crcBase p.code) cursor acc payload).length = 11 * payload.length + 1 := by
    induction payload generalizing cursor acc with
    | nil => rfl
    | cons byte rest ih =>
      simp only [loopEvents, List.length_append, ih, List.length_cons]
      change 1 + (10 + (11 * rest.length + 1)) = 11 * (rest.length + 1) + 1
      omega
  rw [crcSchedule, List.length_map, List.length_append, List.length_append, loopLen, Array.length_toList]
  change 8 + (11 * bytes.size + 1 + 13) = _
  omega

end Snappy.FrameUncompress.RISCV64

import SnappyProofs.FrameUncompress.RISCV64CrcRun
import SnappyProofs.UncompressBlock.RISCV64TransferReference

noncomputable section

namespace Snappy.FrameUncompress.RISCV64

open SnappyProofs.RISCV64Scalar
open Snappy.Crc32c.RISCV64 (Payload)
open Snappy.UncompressBlock.RISCV64 (ByteView)

theorem payloadFromIndexed (memory : Memory) (base : Addr) (data : List UInt8)
    (view : ∀ i (inside : i < data.length), memory.read8 (base + BitVec.ofNat 64 i) = (data[i]'inside).toBitVec) :
    Payload memory base data := by
  induction data generalizing base with
  | nil => exact True.intro
  | cons byte rest ih =>
    refine ⟨?_, ih (base + 1#64) ?_⟩
    · have first := view 0 (by simp)
      simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, List.getElem_cons_zero] using first
    · intro i inside
      have later := view (i + 1) (by simp only [List.length_cons]; omega)
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_comm 1 i]
      exact later

theorem payloadFromByteView {memory : Memory} {base : Addr} {bytes : ByteArray} (view : ByteView memory base bytes) :
    Payload memory base bytes.data.toList := by
  apply payloadFromIndexed
  intro i inside
  have valid : i < bytes.size := by rwa [Array.length_toList] at inside
  rw [view i valid, getElem!_pos bytes i valid, Array.getElem_toList]
  rfl

theorem crcReady {start : Invocation} {before after : Cursor start} {offset : Nat} {bytes : ByteArray}
    (setup : CrcSetup start before after) (sp : before.cpu.reg 2 = start.place.stack)
    (pointer : before.memory.read64 (stackSlot start.place 12) = start.place.output + BitVec.ofNat 64 offset)
    (length : (before.memory.read64 (stackSlot start.place 13)).toNat = bytes.size)
    (range : offset + bytes.size ≤ start.place.outputBytes.size)
    (payload : ByteView before.memory (start.place.output + BitVec.ofNat 64 offset) bytes) :
    CrcReady start after offset bytes := by
  refine ⟨setup.pc, setup.ra, (setup.registers 2 (by decide) (by decide) (by decide)).trans sp,
    setup.descriptor, setup.output, ?_, ?_, range, ?_⟩
  · rw [setup.memory, pointer]
  · rw [setup.memory, length]
  · rw [setup.memory]
    exact payloadFromByteView payload

end Snappy.FrameUncompress.RISCV64

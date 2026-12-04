import SnappyProofs.FrameCompress.RISCV64JumpControl

noncomputable section

namespace Snappy.FrameCompress.RISCV64
open LeanRV64D LeanRV64D.Functions SnappyProofs.RISCV64Scalar
open Snappy.Compress.RISCV64
open Snappy.Crc32c.RISCV64 (Site)
open Snappy.ReadLength.RISCV64 (Event)
open Snappy.GetUncompressedLength.RISCV64 (stackAddress)

theorem store_slot {start : Invocation} {image : Encoder.Image} (entry : Entry image start)
    (cur : Cursor start) {offset : Nat} (slot : Fin 14) (src : Reg)
    (located : siteAt (reviewed offset).1 = some (reviewed offset))
    (siteOffset : (reviewed offset).1 = offset)
    (pc : cur.cpu.pc = start.place.code + BitVec.ofNat 64 offset)
    (op : (reviewed offset).2.1.bytes.length = 2 ∧
      (reviewed offset).2.2 = .C_SDSP (BitVec.ofNat 6 slot.val, .Regidx src))
    (stack : cur.cpu.reg 2 = start.place.stackBase) :
    ∃ after : Cursor start,
      Retires start.place.code (Snappy.ReadLength.RISCV64.site start.place.code offset 2
        [⟨.write, start.place.stackAt (8 * slot.val),8⟩]) cur.machine after.machine ∧
      after.cpu = cur.cpu.advance 2 ∧ after.memory = cur.memory.write64
        (start.place.stackAt (8 * slot.val)) (cur.cpu.reg src) := by
  obtain ⟨atSlot, owns, align⟩ := frameAddress entry slot stack
  have place : cur.cpu.pc = start.place.code + BitVec.ofNat 64 (reviewed offset).1 := by rwa [siteOffset]
  obtain ⟨after, stored, view, mem⟩ := storeStackAt entry cur located place (BitVec.ofNat 6 slot.val) src op
    (atSlot.symm ▸ owns) (atSlot.symm ▸ align)
  have seen : wrapperObserved cur.cpu (reviewed offset) =
      Snappy.ReadLength.RISCV64.site start.place.code offset 2 [⟨.write,start.place.stackAt (8 * slot.val),8⟩] := by
    unfold wrapperObserved Snappy.ReadLength.RISCV64.site
    rw [pc, op.1, op.2]
    change _ ++ ([⟨.write, stackAddress cur.cpu (BitVec.ofNat 6 slot.val),8⟩] : Event) = _
    rw [atSlot]
  exact ⟨after, seen ▸ stored, view, by rwa [atSlot] at mem⟩

end Snappy.FrameCompress.RISCV64

import SnappyProofs.FrameUncompress.RISCV64CallRows
import SnappyProofs.GetUncompressedLength.RISCV64Publish

noncomputable section

namespace Snappy.FrameUncompress.RISCV64

open LeanRV64D LeanRV64D.Functions SnappyProofs.RISCV64Scalar
open Snappy.ReadLength.RISCV64 (Region site containsOffset)
open Snappy.GetUncompressedLength.RISCV64 (stackAddress stackImmediate byteOffsetNat retireStackLoad)

def stackSlot (place : Placement) (slot : Fin 16) : Addr :=
  place.stack + BitVec.ofNat 64 (8 * slot.val)

theorem stackRowAddress {start : Invocation} (entry : Entry start) (cpu : CPU)
    (sp : cpu.reg 2 = start.place.stack) (slot : Fin 16) :
    stackAddress cpu (BitVec.ofNat 6 slot.val) = stackSlot start.place slot ∧
      start.place.frame.contains (stackSlot start.place slot) 8 ∧
      (stackSlot start.place slot).toNat % 8 = 0 := by
  have encoded : ∀ j : Fin 16, (stackImmediate (BitVec.ofNat 6 j.val)).signExtend 64 =
      BitVec.ofNat 64 (8 * j.val) := by decide +kernel
  have belongs : start.place.frame ∈ start.place.mutable := by simp [Placement.mutable]
  have area := entryMutable entry belongs
  have bound := slot.isLt
  refine ⟨by simp only [stackAddress, sp, encoded slot, stackSlot],
    containsOffset area (offset := 8 * slot.val) (width := 8) (by change _ ≤ 128; omega) (by decide), ?_⟩
  change (start.place.frame.base + BitVec.ofNat 64 (8 * slot.val)).toNat % 8 = 0
  rw [byteOffsetNat area (by change 8 * slot.val < 128; omega)]
  have aligned := entry.stackAlign
  change (start.place.stack.toNat + 8 * slot.val) % 8 = 0
  omega

theorem loadStackRow {start : Invocation} (entry : Entry start) (before : Cursor start)
    {offset : Nat} (slot : Fin 16) (dst : Reg)
    (row : AtRow offset 2 (.C_LDSP (BitVec.ofNat 6 slot.val, .Regidx dst)))
    (pc : before.cpu.pc = start.place.code + BitVec.ofNat 64 offset)
    (sp : before.cpu.reg 2 = start.place.stack) :
    ∃ after : Cursor start, Retires start.place.code
      (site start.place.code offset 2 [⟨.read, stackSlot start.place slot, 8⟩])
      before.machine after.machine ∧
      after.cpu = (before.cpu.put dst (before.memory.read64 (stackSlot start.place slot))).advance 2 ∧
      after.memory = before.memory := by
  obtain ⟨address, owned, alignment⟩ := stackRowAddress entry before.cpu sp slot
  have belongs : start.place.frame ∈ start.place.mutable := by simp [Placement.mutable]
  let seed := setNextPC before.machine (before.cpu.advance 2).pc
  have stable := before.system.trans (SystemRegistersAgree.setNextPC before.machine (before.cpu.advance 2).pc)
  have grant := entry.grants.read seed before.memory (stackSlot start.place slot) 8 stable before.grantsStable
    ⟨_, List.mem_append_right _ belongs, owned⟩ (.inr (.inr ⟨rfl, alignment⟩))
  rw [← address] at grant
  have ran := retireStackLoad before.machine before.cpu before.memory before.registers before.ram
    (BitVec.ofNat 6 slot.val) dst grant.bare ⟨grant.data, grant.physical, grant.ordinary, grant.accessible⟩
  have pcAt : before.cpu.pc = start.place.code + BitVec.ofNat 64 (localRow offset).offset := by rwa [row.offsetEq]
  rw [address] at ran
  have retire : RegisterRetires before.machine (localRow offset).encoding.bytes.length (localRow offset).instruction
      ((before.cpu.put dst (before.memory.read64 (stackSlot start.place slot))).advance 2) := by
    rwa [row.widthEq, row.instructionEq]
  obtain ⟨after, step, cpu, mem⟩ := advanceRegister entry before row.present pcAt retire
  have observed : wrapperObserved before.cpu (localRow offset) =
      site start.place.code offset 2 [⟨.read, stackSlot start.place slot, 8⟩] := by
    simp only [wrapperObserved, row.widthEq, row.instructionEq, pc, site]
    change Snappy.ReadLength.RISCV64.instructionFetch _ _ ++
      [⟨.read, stackAddress before.cpu (BitVec.ofNat 6 slot.val), 8⟩] = _
    rw [address]
  exact ⟨after, observed ▸ step, cpu, mem⟩

theorem saveStackRow {start : Invocation} (entry : Entry start) (before : Cursor start)
    {offset : Nat} (slot : Fin 16) (src : Reg)
    (row : AtRow offset 2 (.C_SDSP (BitVec.ofNat 6 slot.val, .Regidx src)))
    (pc : before.cpu.pc = start.place.code + BitVec.ofNat 64 offset)
    (even : offset % 2 = 0) (sp : before.cpu.reg 2 = start.place.stack) :
    ∃ after : Cursor start, Retires start.place.code
      (site start.place.code offset 2 [⟨.write, stackSlot start.place slot, 8⟩])
      before.machine after.machine ∧ after.cpu = before.cpu.advance 2 ∧
      after.memory = before.memory.write64 (stackSlot start.place slot) (before.cpu.reg src) := by
  have member : start.place.frame ∈ start.place.mutable := by simp [Placement.mutable]
  obtain ⟨address, owned, alignment⟩ := stackRowAddress entry before.cpu sp slot
  exact storeStackRow entry before _ src row pc even member _ address owned alignment

end Snappy.FrameUncompress.RISCV64

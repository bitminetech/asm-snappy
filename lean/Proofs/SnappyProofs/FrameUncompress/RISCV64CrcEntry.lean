import SnappyProofs.FrameUncompress.RISCV64CrcCode
import SnappyProofs.FrameUncompress.RISCV64CrcSetup

noncomputable section

namespace Snappy.FrameUncompress.RISCV64

open LeanRV64D SnappyProofs.RISCV64Scalar SnappyProofs.ARM64Memory
open Snappy.ReadLength.RISCV64 (Region containsOffset)
open Snappy.GetUncompressedLength.RISCV64 (containedAt)
open Snappy.Crc32c.RISCV64 (CallInput CallCode DataPolicy LoadGrant payloadStart payloadCount tableAddress tableStart Payload)

structure CrcReady (start : Invocation) (cursor : Cursor start) (offset : Nat) (bytes : ByteArray) : Prop where
  pc : cursor.cpu.pc = crcBase start.place.code
  ra : cursor.cpu.reg 1 = start.place.code + 330#64
  sp : cursor.cpu.reg 2 = start.place.stack
  descriptor : cursor.cpu.reg 10 = stackSlot start.place 12
  output : cursor.cpu.reg 11 = stackSlot start.place 10
  pointer : cursor.memory.read64 (stackSlot start.place 12) = start.place.output + BitVec.ofNat 64 offset
  length : (cursor.memory.read64 (stackSlot start.place 13)).toNat = bytes.size
  range : offset + bytes.size ≤ start.place.outputBytes.size
  payload : Payload cursor.memory (start.place.output + BitVec.ofNat 64 offset) bytes.data.toList

private theorem crcStackRead {start : Invocation} (entry : Entry start) (cursor : Cursor start)
    (sp : cursor.cpu.reg 2 = start.place.stack) (slot : Fin 16)
    (state : RegisterMachine) (stable : SystemRegistersAgree start.machine state) :
    LoadGrant state cursor.memory (stackSlot start.place slot) 8 := by
  obtain ⟨_, owned, alignment⟩ := stackRowAddress entry cursor.cpu sp slot
  have member : start.place.frame ∈ start.place.mutable := by simp [Placement.mutable]
  have read := entry.grants.read state cursor.memory _ 8 stable cursor.grantsStable
    ⟨_, List.mem_append_right _ member, owned⟩ (.inr (.inr ⟨rfl, alignment⟩))
  exact ⟨read.data, read.physical, read.ordinary, read.accessible⟩

private theorem crcTableRead {start : Invocation} (entry : Entry start) (cursor : Cursor start)
    (i : Fin 256) :
    let address := start.place.table.base + BitVec.ofNat 64 (4 * i.val)
    start.place.table.contains address 4 ∧ address.toNat % 4 = 0 ∧
      cursor.memory.read32 address = (SnappyModels.Crc32c.tableWords[i.val]!).toBitVec := by
  let table := start.place.table
  have borrowed : table ∈ start.place.borrowed := by simp [table, Placement.borrowed]
  have valid := entry.mapped table (List.mem_append_left _ (List.mem_append_right _ borrowed))
  have high := i.isLt
  have room := containsOffset valid (offset := 4 * i.val) (width := 4) (by change _ ≤ 1024; omega) (by decide)
  have alignment : table.base.toNat % 4 = 0 := by
    have address : table.base = start.place.code + 500#64 := by
      change (start.place.code - 2192#64) + BitVec.ofNat 64 Snappy.Crc32c.RISCV64.tableOffset = _
      have exactOffset : BitVec.ofNat 64 Snappy.Crc32c.RISCV64.tableOffset = 2692#64 := by decide +kernel
      rw [exactOffset]
      bv_omega
    rw [address, BitVec.toNat_add]
    change ((start.place.code.toNat + 500) % (2^64)) % 4 = 0
    rw [Nat.mod_mod_of_dvd _ (by decide : 4 ∣ 2^64), Nat.add_mod, entry.codeAlign]
  refine ⟨room, ?_, ?_⟩
  · rw [Snappy.GetUncompressedLength.RISCV64.byteOffsetNat valid (by change 4 * i.val < 1024; omega)]
    omega
  · refine (read32_eq_of_cells _ _ _ ?_).trans (entry.crcTable i)
    intro k small
    exact borrowedCells entry cursor (List.mem_append_right _ borrowed) (containedAt valid room small).2

theorem crcData {start : Invocation} (entry : Entry start) (cursor : Cursor start)
    {offset : Nat} {bytes : ByteArray} (ready : CrcReady start cursor offset bytes) :
    DataPolicy cursor.machine cursor.memory cursor.cpu := by
  have pointer : payloadStart cursor.memory cursor.cpu = start.place.output + BitVec.ofNat 64 offset := by
    rw [payloadStart, ready.descriptor, ready.pointer]
  have count : (payloadCount cursor.memory cursor.cpu).toNat = bytes.size := by
    rw [payloadCount, ready.descriptor, slotWordNext _ 12 (by decide)]
    exact ready.length
  have table (i : Fin 256) : tableAddress cursor.cpu i = start.place.table.base + BitVec.ofNat 64 (4 * i.val) := by
    rw [tableAddress, tableStart, ready.pc]
    rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro state stable
    rw [ready.descriptor]
    exact crcStackRead entry cursor ready.sp 12 state (cursor.system.trans stable)
  · intro state stable
    rw [ready.descriptor, slotWordNext _ 12 (by decide)]
    exact crcStackRead entry cursor ready.sp 13 state (cursor.system.trans stable)
  · intro state stable i small
    rw [count] at small
    rw [pointer, BitVec.add_assoc, ← BitVec.ofNat_add]
    have range := ready.range
    have owned := outputContained entry (offset := offset + i) (length := 1) (by omega)
    have read := entry.grants.read state cursor.memory _ 1 (cursor.system.trans stable) cursor.grantsStable
      ⟨start.place.outputBytes, List.mem_append_right _ (by simp [Placement.mutable]), owned⟩ (.inl rfl)
    exact ⟨read.data, read.physical, read.ordinary, read.accessible⟩
  · intro state stable i
    rw [table i]
    obtain ⟨room, alignment, _⟩ := crcTableRead entry cursor i
    have member : start.place.table ∈ start.place.borrowed := by simp [Placement.borrowed]
    have read := entry.grants.read state cursor.memory _ 4 (cursor.system.trans stable) cursor.grantsStable
      ⟨_, List.mem_append_left _ member, room⟩ (.inr (.inl ⟨rfl, alignment⟩))
    exact ⟨read.data, read.physical, read.ordinary, read.accessible⟩
  · intro i
    rw [table i]
    exact (crcTableRead entry cursor i).2.2
  · intro state stable
    rw [ready.output]
    obtain ⟨_, owned, align⟩ := stackRowAddress entry cursor.cpu ready.sp 10
    have member : start.place.frame ∈ start.place.mutable := by simp [Placement.mutable]
    have write := entry.grants.write state cursor.memory _ 8 (cursor.system.trans stable) cursor.grantsStable
      ⟨_, member, owned⟩ (.inr (.inr ⟨rfl, align⟩))
    exact ⟨write.data, write.physical, write.ordinary⟩

theorem crcCallInput {start : Invocation} (entry : Entry start) (cursor : Cursor start)
    {offset : Nat} {bytes : ByteArray} (ready : CrcReady start cursor offset bytes)
    (code : CallCode cursor.machine cursor.memory (crcBase start.place.code)) :
    CallInput cursor.machine cursor.memory cursor.cpu bytes := by
  have pointer : payloadStart cursor.memory cursor.cpu = start.place.output + BitVec.ofNat 64 offset := by
    rw [payloadStart, ready.descriptor, ready.pointer]
  have length : (payloadCount cursor.memory cursor.cpu).toNat = bytes.size := by
    rw [payloadCount, ready.descriptor, slotWordNext _ 12 (by decide)]
    exact ready.length
  obtain ⟨_, room, align⟩ := stackRowAddress entry cursor.cpu ready.sp 10
  have frame : start.place.frame ∈ start.place.mutable := by simp [Placement.mutable]
  have write := entry.grants.write cursor.machine cursor.memory _ 8 cursor.system cursor.grantsStable
    ⟨_, frame, room⟩ (.inr (.inr ⟨rfl, align⟩))
  refine ⟨cursor.registers, cursor.ram, cursor.profile entry, cursor.bare entry, ?_, crcData entry cursor ready,
    length.symm, ?_, pointer.symm ▸ ready.payload, ready.output.symm ▸ write.accessible, ?_, ?_⟩
  · exact ready.pc.symm ▸ code
  · rw [pointer, BitVec.toNat_add, BitVec.toNat_ofNat]
    have bound := entry.outputEnd
    have range := ready.range
    rw [Nat.mod_eq_of_lt (by omega : offset < 2^64),
      Nat.mod_eq_of_lt (by omega : start.place.output.toNat + offset < 2^64)]
    omega
  · rw [ready.pc, ready.output]
    exact crcOutputSeparate entry cursor ready.sp
  · rw [ready.ra]
    have n : (start.place.code + 330#64).toNat = start.place.code.toNat + 330 :=
      Snappy.GetUncompressedLength.RISCV64.byteOffsetNat (wrapperValid entry) (offset := 330) (by change 330 < 498; decide)
    have alignCode := entry.codeAlign
    simp only [BitVec.getLsbD, Nat.testBit_zero, n, decide_eq_false_iff_not]
    omega

end Snappy.FrameUncompress.RISCV64

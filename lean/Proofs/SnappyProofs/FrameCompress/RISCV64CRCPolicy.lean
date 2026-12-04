import SnappyProofs.FrameCompress.RISCV64CRCInput

noncomputable section

set_option maxHeartbeats 12000000

namespace Snappy.FrameCompress.RISCV64
open LeanRV64D LeanRV64D.Functions SnappyProofs.RISCV64Scalar
open Snappy.Compress.RISCV64
open Snappy.ReadLength.RISCV64 (Region containsOffset separatedPoint)
open Snappy.GetUncompressedLength.RISCV64 (byteOffsetNat containedAt)
open Snappy.Crc32c.RISCV64 (CallInput DataPolicy LoadGrant StoreGrant)
open SnappyProofs.ARM64Memory

theorem crc_source_word {start : Invocation} {cur : Cursor start} {position width : Nat}
    (ready : CRCReady start cur position width) :
    Snappy.Crc32c.RISCV64.payloadStart cur.memory cur.cpu = chunkAddress start.place position := by
  unfold Snappy.Crc32c.RISCV64.payloadStart
  rw [ready.descriptor]
  exact ready.source

theorem crc_count_word {start : Invocation} {cur : Cursor start} {position width : Nat}
    (ready : CRCReady start cur position width) :
    (Snappy.Crc32c.RISCV64.payloadCount cur.memory cur.cpu).toNat = width := by
  unfold Snappy.Crc32c.RISCV64.payloadCount
  have next : start.place.stackAt 80 + 8#64 = start.place.stackAt 88 := by
    unfold Placement.stackAt
    rw [BitVec.add_assoc]
    rfl
  rw [ready.descriptor, next]
  exact ready.count

private theorem frameAligned {start : Invocation} {raw : Encoder.Image} (entry : Entry raw start)
    {offset : Nat} (fits : offset < 112) (aligned : offset % 8 = 0) :
    (start.place.stackAt offset).toNat % 8 = 0 := by
  have stack := entry.alignment.2.1
  change (start.place.stack.base + BitVec.ofNat 64 offset).toNat % 8 = 0
  rw [byteOffsetNat (stackValid entry) fits, Nat.add_mod, aligned]
  change (start.place.stackBase.toNat % 8 + 0) % 8 = 0
  omega

theorem crc_output_allowed {start : Invocation} {raw : Encoder.Image} (entry : Entry raw start)
    {cur : Cursor start} {position width : Nat} (ready : CRCReady start cur position width)
    (later : RegisterMachine) (held : SystemRegistersAgree cur.machine later) :
    Snappy.ReadLength.RISCV64.WriteGrant cur.memory later (cur.cpu.reg 11) 8 := by
  rw [ready.output]
  apply entry.grants.write _ _ _ _ (cur.system.trans held) cur.permissions
    (.inl (stackWithin entry (index := 96) (by decide) (by decide)))
  exact .inr ⟨.inr (.inr rfl), frameAligned entry (offset := 96) (by decide) (by decide)⟩

theorem crc_data_policy {start : Invocation} {raw : Encoder.Image} (entry : Entry raw start)
    {cur : Cursor start} {position width : Nat} (ready : CRCReady start cur position width) :
    DataPolicy cur.machine cur.memory cur.cpu := by
  have descriptorLoad (state : RegisterMachine) (held : SystemRegistersAgree cur.machine state)
      (offset : Nat) (fits : offset + 8 ≤ 112) (aligned : offset % 8 = 0) :
      LoadGrant state cur.memory (start.place.stackAt offset) 8 := by
    have read := entry.grants.read state cur.memory _ 8 (cur.system.trans held) cur.permissions
      (.inr (.inl (stackWithin entry fits (by decide)))) (.inr ⟨.inr (.inr rfl),
        frameAligned entry (by omega) aligned⟩)
    exact ⟨read.data, read.physical, read.ordinary, read.accessible⟩
  have tableGeometry := entry.valid start.place.crcTable (by simp)
  have tableAddress (index : Fin 256) :
      Snappy.Crc32c.RISCV64.tableAddress cur.cpu index = start.place.crcTable.base + BitVec.ofNat 64 (4 * index.val) := by
    unfold Snappy.Crc32c.RISCV64.tableAddress Snappy.Crc32c.RISCV64.tableStart
    rw [ready.pc]
    rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro state held
    rw [ready.descriptor]
    exact descriptorLoad state held 80 (by decide) (by decide)
  · intro state held
    rw [ready.descriptor, show start.place.stackAt 80 + 8#64 = start.place.stackAt 88 by unfold Placement.stackAt; rw [BitVec.add_assoc]; rfl]
    exact descriptorLoad state held 88 (by decide) (by decide)
  · intro state held offset within
    rw [crc_count_word ready] at within
    rw [crc_source_word ready]
    have payload := loadPayload entry ready.fits within
    have read := entry.grants.read state cur.memory _ 1 (cur.system.trans held) cur.permissions
      (.inl (.inr (.inl payload))) (.inl rfl)
    exact ⟨read.data, read.physical, read.ordinary, read.accessible⟩
  · intro state held index
    rw [tableAddress]
    have fits : 4 * index.val + 4 ≤ start.place.crcTable.size := by change _ ≤ 1024; omega
    have owned := containsOffset tableGeometry fits (by decide : 0 < 4)
    have aligned : (start.place.crcTable.base + BitVec.ofNat 64 (4 * index.val)).toNat % 4 = 0 := by
      rw [byteOffsetNat tableGeometry (by change 4 * index.val < 1024; omega), Nat.add_mod]
      have cell : 4 * index.val % 4 = 0 := by omega
      rw [cell]
      have tableEven : start.place.crcTable.base.toNat % 4 = 0 := by
        have code := crc_base_aligned entry
        change (crcBase start.place.code + BitVec.ofNat 64 Snappy.Crc32c.RISCV64.tableOffset).toNat % 4 = 0
        rw [BitVec.toNat_add, Nat.mod_mod_of_dvd _ (by decide : 4 ∣ 2 ^ 64)]
        rw [Nat.add_mod (n := 4), code]
        decide +kernel
      rw [tableEven]
    have read := entry.grants.read state cur.memory _ 4 (cur.system.trans held) cur.permissions
      (.inl (.inr (.inr (.inr (.inr owned))))) (.inr ⟨.inr (.inl rfl), aligned⟩)
    exact ⟨read.data, read.physical, read.ordinary, read.accessible⟩
  · intro index
    rw [tableAddress, ← entry.tableLoaded index]
    apply read32_eq_of_cells
    intro i hi
    rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat]
    apply cur.cells
    intro write
    exact entry.tableSeparate _ write (containsOffset tableGeometry
      (by change 4 * index.val + i + 1 ≤ 1024; omega) (by decide))
  · intro later held
    have write := crc_output_allowed entry ready later held
    exact ⟨write.data, write.physical, write.ordinary⟩

theorem crc_call_input {start : Invocation} {raw : Encoder.Image} (entry : Entry raw start)
    {cur : Cursor start} {position width : Nat} (ready : CRCReady start cur position width) :
    CallInput cur.machine cur.memory cur.cpu (chunkBytes start.place position width) := by
  have span := stackWithin entry (index := 96) (width := 8) (by decide) (by decide)
  have full := entry.valid start.place.fullStack (by simp)
  have source := input_geometric entry
  have codeValid := entry.valid start.place.crcCode (by simp [Placement.executable])
  have codeApart := entry.codeDataSeparate start.place.crcCode (by simp [Placement.executable])
    start.place.fullStack (by simp)
  refine ⟨cur.registers, cur.ram, cursorProfile entry cur, entry.bare.after cur.system, ?_,
    crc_data_policy entry ready, ?_, ?_, ?_, (crc_output_allowed entry ready _ (fun _ _ => rfl)).accessible,
    ?_, ?_⟩
  · rw [ready.pc]
    exact crcCallCode entry cur
  · rw [crc_count_word ready, chunkBytes_size ready.fits]
  · rw [crc_source_word ready, chunkBytes_size ready.fits]
    by_cases nonempty : width = 0
    · have base : (chunkAddress start.place position).toNat ≤ start.place.payload.base.toNat + position := by
        unfold chunkAddress
        rw [BitVec.toNat_add, BitVec.toNat_ofNat]
        omega
      have bounded : start.place.payload.base.toNat + start.place.bytes.length ≤ 2 ^ 56 := source.2
      omega
    · unfold chunkAddress
      rw [byteOffsetNat source.1 (by change position < start.place.bytes.length; have := ready.fits; omega)]
      have length : start.place.payload.size = start.place.bytes.length := rfl
      have fit := ready.fits
      omega
  · rw [crc_source_word ready]
    exact crcPayload entry
  · intro address seen i hi equal
    obtain ⟨offset, small, atAddr⟩ := seen
    have code : start.place.crcCode.contains address 1 := by
      rw [atAddr, ready.pc]
      exact containsOffset codeValid (by change offset + 1 ≤ 100; omega) (by decide)
    have written : start.place.fullStack.contains (cur.cpu.reg 11 + BitVec.ofNat 64 i) 1 := by
      rw [ready.output]
      obtain ⟨inside, h⟩ := containedAt full span hi
      exact h
    exact separatedPoint codeApart code (equal.symm ▸ written)
  · change ((cur.cpu.reg 1).getLsbD 0) = false
    have baseEven : start.place.code.toNat % 2 = 0 := by have h := entry.alignment.1; omega
    rw [ready.link, BitVec.getLsbD, Nat.testBit_zero, BitVec.toNat_add,
      Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 2 ^ 64), Nat.add_mod (n := 2), baseEven]
    rfl

end Snappy.FrameCompress.RISCV64

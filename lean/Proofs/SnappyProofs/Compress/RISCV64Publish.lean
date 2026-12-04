import SnappyProofs.Compress.RISCV64OutputGate
import SnappyProofs.Compress.RISCV64Store

noncomputable section

set_option maxRecDepth 10000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

namespace Snappy.Compress.RISCV64

open LeanRV64D LeanRV64D.Functions SnappyProofs.RISCV64Scalar
open Snappy.ReadLength.RISCV64 (Event Region containsOffset)
open Snappy.GetUncompressedLength.RISCV64 (byteOffsetNat containedAt)
open Snappy.Crc32c.RISCV64 (Site)

def metadataRegion (p : Placement) : Region := ⟨p.output.base + 8, 16⟩

theorem metadataGeometry {start : Invocation} {raw : Encoder.Image} (entry : Entry raw start)
    (capacity : 24 ≤ start.place.outputCapacity) :
    (metadataRegion start.place).valid ∧ (metadataRegion start.place).base.toNat = start.place.output.base.toNat + 8 := by
  have available := entry.outputGeometric.2
  have output := entry.valid start.place.output (by simp)
  have base : (metadataRegion start.place).base.toNat = start.place.output.base.toNat + 8 := by
    change (start.place.output.base + BitVec.ofNat 64 8).toNat = _
    exact byteOffsetNat output (by omega)
  refine ⟨?_, base⟩
  change (metadataRegion start.place).base.toNat + 16 ≤ 2 ^ 64
  rw [base]
  change start.place.output.base.toNat + start.place.output.size ≤ 2 ^ 64 at output
  omega

theorem metadataStore {start : Invocation} {raw : Encoder.Image} (entry : Entry raw start) (cur : Cursor start)
    {site : Site} (located : siteAt site.1 = some site) (placed : cur.cpu.pc = start.place.code + BitVec.ofNat 64 site.1)
    (base src : Reg) (imm : BitVec 12) (relative : Nat) (within : relative + 8 ≤ 16)
    (aligned : relative % 8 = 0) (allowed : ProducesOutput start.place)
    (address : cur.cpu.reg base + imm.signExtend 64 = (metadataRegion start.place).base + BitVec.ofNat 64 relative)
    (form : site.2.1.bytes.length = 4 ∧ site.2.2 = .STORE (imm, .Regidx src, .Regidx base, 8)) :
    ∃ after : Cursor start, Encoder.Retirement wrapperImage start.place.code
      (Snappy.ReadLength.RISCV64.site start.place.code site.1 4
        [⟨.write, (metadataRegion start.place).base + BitVec.ofNat 64 relative, 8⟩]) cur.machine after.machine ∧
      after.cpu = cur.cpu.advance 4 ∧
      after.memory = cur.memory.write64 ((metadataRegion start.place).base + BitVec.ofNat 64 relative) (cur.cpu.reg src) := by
  have capacity : 24 ≤ start.place.outputCapacity := by
    have cap := allowed.2.2
    unfold requiredCapacity at cap
    omega
  have ⟨valid, baseNat⟩ := metadataGeometry entry capacity
  have owned : (metadataRegion start.place).contains (cur.cpu.reg base + imm.signExtend 64) 8 := by
    rw [address]
    exact containsOffset valid within (by decide)
  have align : (cur.cpu.reg base + imm.signExtend 64).toNat % 8 = 0 := by
    rw [address, byteOffsetNat valid (by change relative < 16; omega), baseNat]
    have alignedBase := entry.alignment.2.2.2.1
    omega
  obtain ⟨after, step, cpu, ram⟩ := store64At entry cur located placed base src imm form
    (.inr (.inl ⟨allowed, owned⟩)) align
    (fun i small => by
      have ⟨index, grant⟩ := containedAt valid owned small
      exact ⟨index, .inr (.inl ⟨allowed, grant⟩)⟩)
  have event : observed cur.cpu site = Snappy.ReadLength.RISCV64.site start.place.code site.1 4
      [⟨.write, (metadataRegion start.place).base + BitVec.ofNat 64 relative, 8⟩] := by
    unfold observed Snappy.ReadLength.RISCV64.site
    rw [placed, form.1, form.2]
    change _ ++ ([⟨.write, cur.cpu.reg base + imm.signExtend 64, 8⟩] : Event) = _
    rw [address]
  exact ⟨after, event ▸ step, cpu, by simpa only [address] using ram⟩

def publishTrace (p : Placement) : List Event :=
  [Snappy.ReadLength.RISCV64.site p.code 168 2 [⟨.read, p.stackAt 80, 8⟩],
   Snappy.ReadLength.RISCV64.site p.code 170 4,
   Snappy.ReadLength.RISCV64.site p.code 174 2,
   Snappy.ReadLength.RISCV64.site p.code 176 2,
   Snappy.ReadLength.RISCV64.site p.code 178 4 [⟨.write, p.output.base + 8#64, 8⟩],
   Snappy.ReadLength.RISCV64.site p.code 182 4 [⟨.write, p.output.base + 16#64, 8⟩],
   Snappy.ReadLength.RISCV64.site p.code 186 2,
   Snappy.ReadLength.RISCV64.site p.code 188 2]

def publishMemory (p : Placement) (m : Memory) (size : Nat) : Memory :=
  (m.write64 (p.output.base + 8#64) 24).write64 (p.output.base + 16#64) (BitVec.ofNat 64 size)

theorem publishCount {start : Invocation} {raw : Encoder.Image} (entry : Entry raw start) (cur : Cursor start)
    (pc168 : cur.cpu.pc = start.place.code + 168#64) (regs : SuccessRegisters start.place cur.cpu)
    (size : Nat) (cursor : cur.memory.read64 (start.place.stackAt 80) =
      start.place.outputPayload.base + BitVec.ofNat 64 size) :
    ∃ after : Cursor start, Encoder.Path wrapperImage start.place.code (publishTrace start.place |>.take 4)
      cur.machine after.machine ∧ after.cpu.pc = start.place.code + 178#64 ∧
      after.cpu.reg 5 = BitVec.ofNat 64 size ∧ after.cpu.reg 6 = 24 ∧
      (∀ r : Reg, r ≠ 5#5 → r ≠ 6#5 → after.cpu.reg r = cur.cpu.reg r) ∧ after.memory = cur.memory := by
  obtain ⟨loaded, step168, loadedCPU, loadedMem⟩ := loadStackAt entry cur (site := reviewed 168) rfl pc168
    10 5 regs.stack ⟨rfl, rfl⟩
  have pc170 : loaded.cpu.pc = start.place.code + 170#64 := by simp [loadedCPU, CPU.advance, CPU.put, pc168, BitVec.add_assoc]
  obtain ⟨relative, step170, relativeCPU, relativeMem⟩ := registerAt entry loaded (site := reviewed 170)
    rfl rfl pc170 rfl rfl rfl (Snappy.Uncompress.RISCV64.retireSub loaded.machine loaded.cpu loaded.registers 5 5 20)
  have pc174 : relative.cpu.pc = start.place.code + 174#64 := by
    simp [relativeCPU, CPU.advance, CPU.put, pc170, BitVec.add_assoc]
  obtain ⟨len, step174, lenCPU, lenMem⟩ := registerAt entry relative (site := reviewed 174) rfl rfl pc174
    rfl rfl rfl (retireCompressedAddImmediate relative.machine relative.cpu relative.registers 5 (-24))
  have pc176 : len.cpu.pc = start.place.code + 176#64 := by simp [lenCPU, CPU.advance, CPU.put, pc174, BitVec.add_assoc]
  obtain ⟨after, step176, afterCPU, afterMem⟩ := registerAt entry len (site := reviewed 176) rfl rfl pc176
    rfl rfl rfl (retire_C_LI len.machine len.cpu len.registers 6 24)
  refine ⟨after, .next step168 (.next step170 (.next step174 (.next step176 (.done _)))), ?_, ?_, ?_, ?_,
    afterMem.trans (lenMem.trans (relativeMem.trans loadedMem))⟩
  · simp [afterCPU, CPU.advance, CPU.put, pc176, BitVec.add_assoc]
  · have originalOut : cur.cpu.gprs 20#5 = start.place.output.base := by simpa [CPU.reg] using regs.output
    have finalLength : (start.place.output.base + 24#64 + BitVec.ofNat 64 size - start.place.output.base + (-24#64)) =
        BitVec.ofNat 64 size := by
      rw [BitVec.sub_eq_add_neg]
      calc
        _ = (start.place.output.base + -start.place.output.base) + (24#64 + (-24#64)) +
            BitVec.ofNat 64 size := by ac_rfl
        _ = _ := by rw [BitVec.add_right_neg, BitVec.add_right_neg, BitVec.zero_add, BitVec.zero_add]
    have loadedWord : cur.memory.read64 (start.place.stackAt (8 * (10 : Fin 14).val)) =
        start.place.output.base + 24#64 + BitVec.ofNat 64 size := cursor
    simp [afterCPU, lenCPU, relativeCPU, loadedCPU, CPU.advance, CPU.put, CPU.reg, loadedWord, originalOut,
      Placement.outputPayload] <;> exact finalLength
  · rw [afterCPU]
    rfl
  · intro r five six
    simp [afterCPU, lenCPU, relativeCPU, loadedCPU, CPU.advance, CPU.put, CPU.reg, five, six]

theorem publishValues {start : Invocation} {raw : Encoder.Image} (entry : Entry raw start)
    (cur : Cursor start) (pc178 : cur.cpu.pc = start.place.code + 178#64) (out : cur.cpu.reg 20 = start.place.output.base)
    (size : Nat) (count : cur.cpu.reg 5 = BitVec.ofNat 64 size) (offset : cur.cpu.reg 6 = 24)
    (allowed : ProducesOutput start.place) :
    ∃ after : Cursor start, Encoder.Path wrapperImage start.place.code (publishTrace start.place |>.drop 4)
      cur.machine after.machine ∧ after.cpu.pc = start.place.code + 196#64 ∧ after.cpu.reg 10 = 0 ∧
      (∀ r : Reg, r ≠ 10#5 → after.cpu.reg r = cur.cpu.reg r) ∧
      after.memory = publishMemory start.place cur.memory size := by
  have dest8 : cur.cpu.reg 20 + (8 : BitVec 12).signExtend 64 =
      (metadataRegion start.place).base + BitVec.ofNat 64 0 := by
    rw [out]
    change start.place.output.base + 8#64 = start.place.output.base + 8 + 0#64
    rw [BitVec.add_zero]
    rfl
  obtain ⟨first, step178, firstCPU, firstMem⟩ := metadataStore entry cur (site := reviewed 178) rfl pc178
    20 6 8 0 (by decide) (by decide) allowed dest8 ⟨rfl, rfl⟩
  have pc182 : first.cpu.pc = start.place.code + 182#64 := by
    simp [firstCPU, CPU.advance, pc178, BitVec.add_assoc]
  have dest16 : first.cpu.reg 20 + (16 : BitVec 12).signExtend 64 =
      (metadataRegion start.place).base + BitVec.ofNat 64 8 := by
    rw [firstCPU]
    change cur.cpu.reg 20 + 16#64 = start.place.output.base + 8 + 8#64
    rw [out, BitVec.add_assoc]
    rfl
  obtain ⟨second, step182, secondCPU, secondMem⟩ := metadataStore entry first (site := reviewed 182) rfl pc182
    20 5 16 8 (by decide) (by decide) allowed dest16 ⟨rfl, rfl⟩
  have pc186 : second.cpu.pc = start.place.code + 186#64 := by
    simp [secondCPU, CPU.advance, pc182, BitVec.add_assoc]
  obtain ⟨zero, step186, zeroCPU, zeroMem⟩ := registerAt entry second (site := reviewed 186)
    rfl rfl pc186 rfl rfl rfl (retire_C_LI second.machine second.cpu second.registers 10 0)
  have pc188 : zero.cpu.pc = start.place.code + 188#64 := by
    simp [zeroCPU, CPU.advance, CPU.put, pc186, BitVec.add_assoc]
  have target : zero.cpu.pc + (8 : BitVec 21).signExtend 64 = start.place.code + 196#64 := by
    rw [pc188, BitVec.add_assoc]
    rfl
  obtain ⟨after, step188, afterCPU, afterMem⟩ := registerAt entry zero (site := reviewed 188)
    rfl rfl pc188 rfl rfl rfl (jumpRegisters entry zero 4 8 rfl (evenPC entry target (by decide)))
  have e178 : Encoder.Retirement wrapperImage start.place.code
      (Snappy.ReadLength.RISCV64.site start.place.code 178 4 [⟨.write, start.place.output.base + 8#64, 8⟩])
      cur.machine first.machine := by
    have address : (metadataRegion start.place).base + BitVec.ofNat 64 0 = start.place.output.base + 8#64 := by
      change start.place.output.base + 8#64 + 0#64 = _
      rw [BitVec.add_zero]
    rwa [address] at step178
  have e182 : Encoder.Retirement wrapperImage start.place.code
      (Snappy.ReadLength.RISCV64.site start.place.code 182 4 [⟨.write, start.place.output.base + 16#64, 8⟩])
      first.machine second.machine := by
    have address : (metadataRegion start.place).base + BitVec.ofNat 64 8 = start.place.output.base + 16#64 := by
      change start.place.output.base + 8#64 + 8#64 = _
      rw [BitVec.add_assoc]
      rfl
    rwa [address] at step182
  refine ⟨after, .next e178 (.next e182 (.next step186 (.next step188 (.done _)))), ?_, ?_, ?_, ?_⟩
  · rw [afterCPU]
    exact target
  · rw [afterCPU, zeroCPU]
    rfl
  · intro r different
    simp [afterCPU, zeroCPU, secondCPU, firstCPU, CPU.advance, CPU.put, CPU.reg, different]
  · rw [afterMem, zeroMem, secondMem, firstMem, firstCPU]
    change (cur.memory.write64 ((metadataRegion start.place).base + BitVec.ofNat 64 0) (cur.cpu.reg 6#5)).write64
      ((metadataRegion start.place).base + BitVec.ofNat 64 8) (cur.cpu.reg 5#5) = _
    have savedOffset : cur.cpu.reg 6#5 = 24 := offset
    have savedCount : cur.cpu.reg 5#5 = BitVec.ofNat 64 size := count
    rw [savedOffset, savedCount]
    unfold publishMemory
    change (cur.memory.write64 (start.place.output.base + 8#64 + 0#64) 24).write64
      (start.place.output.base + 8#64 + 8#64) (BitVec.ofNat 64 size) = _
    rw [BitVec.add_zero, BitVec.add_assoc]
    rfl

theorem publish {start : Invocation} {raw : Encoder.Image} (entry : Entry raw start) (cur : Cursor start)
    (pc168 : cur.cpu.pc = start.place.code + 168#64) (regs : SuccessRegisters start.place cur.cpu)
    (size : Nat) (cursor : cur.memory.read64 (start.place.stackAt 80) =
      start.place.outputPayload.base + BitVec.ofNat 64 size) (allowed : ProducesOutput start.place) :
    ∃ after : Cursor start, Encoder.Path wrapperImage start.place.code (publishTrace start.place)
      cur.machine after.machine ∧ after.cpu.pc = start.place.code + 196#64 ∧ after.cpu.reg 10 = 0 ∧
      (∀ r : Reg, r ≠ 5#5 → r ≠ 6#5 → r ≠ 10#5 → after.cpu.reg r = cur.cpu.reg r) ∧
      after.memory = publishMemory start.place cur.memory size := by
  obtain ⟨computed, first, pc, len, shift, firstRegisters, firstMem⟩ := publishCount entry cur pc168 regs size cursor
  have dest : computed.cpu.reg 20 = start.place.output.base := (firstRegisters 20 (by decide) (by decide)).trans regs.output
  obtain ⟨after, last, finalPC, status, lastRegisters, lastMem⟩ :=
    publishValues entry computed pc dest size len shift allowed
  refine ⟨after, ?_, finalPC, status, ?_, ?_⟩
  · rw [← List.take_append_drop 4 (publishTrace start.place)]
    exact first.append last
  · intro r five six ten
    exact (lastRegisters r ten).trans (firstRegisters r five six)
  · rw [lastMem, firstMem]

end Snappy.Compress.RISCV64

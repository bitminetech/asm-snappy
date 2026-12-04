import SnappyProofs.Compress.RISCV64ChunkPack

noncomputable section

set_option maxRecDepth 30000
set_option maxHeartbeats 5500000
set_option linter.unusedSimpArgs false

namespace Snappy.Compress.RISCV64

open LeanRV64D LeanRV64D.Functions SnappyProofs.RISCV64Scalar
open Snappy.ReadLength.RISCV64 (Event pcEven_offset)
open Snappy.GetUncompressedLength.RISCV64 (retireStackArgument stackArgImmediate)

def encoderSetupTrace (p : Placement) : List Event :=
  [Snappy.ReadLength.RISCV64.site p.code 154 2,
   Snappy.ReadLength.RISCV64.site p.code 156 4,
   Snappy.ReadLength.RISCV64.site p.code 160 2,
   Snappy.ReadLength.RISCV64.site p.code 162 4]

structure EncoderArgs (p : Placement) (cpu : CPU) : Prop where
  span : cpu.reg 10 = p.stackAt 88
  table : cpu.reg 11 = p.scratchTable.base
  cursor : cpu.reg 12 = p.stackAt 80
  continuation : cpu.reg 1 = p.code + 166#64
  pc : cpu.pc = encoderBase p.code

theorem linkedEncoderArgs {start : Invocation} {raw : Encoder.Image} (entry : Entry raw start) (cur : Cursor start)
    (pc154 : cur.cpu.pc = start.place.code + 154#64) (regs : SuccessRegisters start.place cur.cpu) :
    ∃ after : Cursor start, Encoder.Path wrapperImage start.place.code (encoderSetupTrace start.place)
      cur.machine after.machine ∧ EncoderArgs start.place after.cpu ∧
      (∀ r : Reg, r ≠ 1#5 → r ≠ 10#5 → r ≠ 11#5 → r ≠ 12#5 → after.cpu.reg r = cur.cpu.reg r) ∧
      after.memory = cur.memory := by
  obtain ⟨span, step154, spanCPU, spanMem⟩ := registerAt entry cur (site := reviewed 154) rfl rfl pc154
    rfl rfl rfl (retireStackArgument cur.machine cur.cpu cur.registers 2 10 22 rfl)
  have pc156 : span.cpu.pc = start.place.code + 156#64 := by
    simp [spanCPU, CPU.advance, CPU.put, pc154, BitVec.add_assoc]
  obtain ⟨table, step156, tableCPU, tableMem⟩ := registerAt entry span (site := reviewed 156) rfl rfl pc156
    rfl rfl rfl (Snappy.Uncompress.RISCV64.retireADDI span.machine span.cpu span.registers 11 19 8)
  have pc160 : table.cpu.pc = start.place.code + 160#64 := by
    simp [tableCPU, CPU.advance, CPU.put, pc156, BitVec.add_assoc]
  obtain ⟨slot, step160, slotCPU, slotMem⟩ := registerAt entry table (site := reviewed 160) rfl rfl pc160
    rfl rfl rfl (retireStackArgument table.machine table.cpu table.registers 4 12 20 rfl)
  have pc162 : slot.cpu.pc = start.place.code + 162#64 := by
    simp [slotCPU, CPU.advance, CPU.put, pc160, BitVec.add_assoc]
  have target : slot.cpu.pc + ((-1282 : BitVec 21).signExtend 64) = encoderBase start.place.code := by
    have displacement : 162#64 + ((-1282 : BitVec 21).signExtend 64) = -1120#64 := by decide +kernel
    rw [pc162, BitVec.add_assoc, displacement]
    exact (BitVec.sub_eq_add_neg _ _).symm
  have aligned : Sail.BitVec.access (slot.cpu.pc + ((-1282 : BitVec 21).signExtend 64)) 0 = 0#1 := by
    rw [target]
    unfold encoderBase
    rw [BitVec.sub_eq_add_neg]
    have codeEven : start.place.code.toNat % 2 = 0 := by have exactValue := entry.alignment.1; omega
    exact pcEven_offset codeEven (by decide +kernel)
  obtain ⟨callee, step162, calleeCPU, calleeMem⟩ := registerAt entry slot (site := reviewed 162) rfl rfl pc162
    rfl rfl rfl (callRegisters entry slot (-1282) aligned)
  have sp : cur.cpu.gprs 2#5 = start.place.stackBase := by simpa [CPU.reg] using regs.stack
  have sc : cur.cpu.gprs 19#5 = start.place.scratch.base := by simpa [CPU.reg] using regs.scratch
  refine ⟨callee, .next step154 (.next step156 (.next step160 (.next step162 (.done _)))), ?_, ?_,
    calleeMem.trans (slotMem.trans (tableMem.trans spanMem))⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simp [calleeCPU, slotCPU, tableCPU, spanCPU, CPU.advance, CPU.put, CPU.reg, sp, Placement.stackAt,
        stackArgImmediate]
    · simp [calleeCPU, slotCPU, tableCPU, spanCPU, CPU.advance, CPU.put, CPU.reg, sc, Placement.scratchTable]
    · simp [calleeCPU, slotCPU, tableCPU, spanCPU, CPU.advance, CPU.put, CPU.reg, sp, Placement.stackAt,
        stackArgImmediate]
    · simp [calleeCPU, CPU.advance, CPU.put, CPU.reg, pc162, BitVec.add_assoc]
    · rw [calleeCPU]
      exact target
  · intro r one ten eleven twelve
    by_cases zero : r = 0#5
    · subst r
      exact (reg_zero _).trans (reg_zero _).symm
    · simp [calleeCPU, slotCPU, tableCPU, spanCPU, CPU.advance, CPU.put, CPU.reg, zero, one, ten, eleven, twelve]

theorem continueChunks {start : Invocation} {raw : Encoder.Image} (entry : Entry raw start) (cur : Cursor start)
    (pc166 : cur.cpu.pc = start.place.code + 166#64) :
    ∃ after : Cursor start, Encoder.Retirement wrapperImage start.place.code
      (Snappy.ReadLength.RISCV64.site start.place.code 166 2) cur.machine after.machine ∧
      after.cpu.pc = start.place.code + 128#64 ∧
      (∀ r : Reg, after.cpu.reg r = cur.cpu.reg r) ∧ after.memory = cur.memory := by
  have target : cur.cpu.pc + ((-38 : BitVec 21).signExtend 64) = start.place.code + 128#64 := by
    have delta : 166#64 + ((-38 : BitVec 21).signExtend 64) = 128#64 := by decide +kernel
    rw [pc166, BitVec.add_assoc, delta]
  obtain ⟨after, step, cpu, mem⟩ := registerAt entry cur (site := reviewed 166) rfl rfl pc166 rfl rfl rfl
    (jumpRegisters entry cur (-19) (-38) rfl (evenPC entry target (by decide)))
  refine ⟨after, ?_, ?_, ?_, mem⟩
  · exact step
  · rw [cpu]
    exact target
  · intro r
    have view : after.cpu = {cur.cpu with pc := cur.cpu.pc + ((-38 : BitVec 21).signExtend 64)} := cpu
    have same := congrArg (fun state : CPU => state.gprs) view
    change after.cpu.gprs = cur.cpu.gprs at same
    simp only [CPU.reg, same]

end Snappy.Compress.RISCV64

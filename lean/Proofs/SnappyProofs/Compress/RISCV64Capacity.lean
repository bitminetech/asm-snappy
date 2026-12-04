import SnappyProofs.Compress.RISCV64Workspace
import SnappyProofs.Compress.RISCV64PlacementRegs

noncomputable section

set_option maxRecDepth 8000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

namespace Snappy.Compress.RISCV64

open LeanRV64D LeanRV64D.Functions SnappyProofs.RISCV64Scalar
open Snappy.ReadLength.RISCV64 (Event Region containsOffset separatedPoint pcEven_offset)
open Snappy.GetUncompressedLength.RISCV64 (retireStackArgument byteOffsetNat)
open SnappyProofs.ARM64Memory

def capacityCallTrace (p : Placement) : List Event :=
  [Snappy.ReadLength.RISCV64.site p.code 58 2, Snappy.ReadLength.RISCV64.site p.code 60 4]

def sizingSuccessTrace (p : Placement) : List Event :=
  (Snappy.CompressSize.RISCV64.imagePrefix ++ Snappy.CompressSize.RISCV64.imageArithmetic ++
    Snappy.CompressSize.RISCV64.imageStore ++ Snappy.CompressSize.RISCV64.imageSuccess).map (Size.event p)

theorem scratchGateRegisters {start : Invocation} {raw : Encoder.Image} (entry : Entry raw start) :
    SuccessRegisters start.place (scratchGateCPU start) ∧
      (scratchGateCPU start).reg 10 = start.place.input.base := by
  have regs := exposedRegisters entry
  obtain ⟨sp, ptr, count, scratch, output, source⟩ := regs
  have fields : ∀ r : Reg, r ≠ 5 → r ≠ 6 → r ≠ 0 →
      (scratchGateCPU start).reg r = (gateCPU start).reg r := by
    intro r h5 h6 h0
    have lf : r ≠ 5#5 := h5
    have rt : r ≠ 6#5 := h6
    have zero : r ≠ 0#5 := h0
    simp [scratchGateCPU, scratchThresholdCPU, scratchUpperCPU, scratchLoadCPU, countGateCPU,
      CPU.advance, CPU.reg, CPU.put, lf, rt, zero]
  exact ⟨⟨(fields 2 (by decide) (by decide) (by decide)).trans sp,
      (fields 9 (by decide) (by decide) (by decide)).trans ptr,
      (fields 18 (by decide) (by decide) (by decide)).trans count,
      (fields 19 (by decide) (by decide) (by decide)).trans scratch,
      (fields 20 (by decide) (by decide) (by decide)).trans output⟩,
    (fields 10 (by decide) (by decide) (by decide)).trans source⟩

theorem linkedSizing {start : Invocation} {raw : Encoder.Image} (entry : Entry raw start) (cur : Cursor start)
    (gate : cur.cpu = scratchGateCPU start) (count : acceptedCount start)
    (enough : 32776 ≤ start.place.scratchCapacity) :
    ∃ after : Cursor start,
      Path raw start.place (capacityCallTrace start.place ++ sizingSuccessTrace start.place) cur.machine after.machine ∧
      after.cpu.pc = start.place.code + 64 ∧ SuccessRegisters start.place after.cpu ∧
      Untouched cur.cpu after.cpu ∧ after.memory = cur.memory.write64 (start.place.stackAt 80) (BitVec.ofNat 64 (requiredCapacity start.place)) := by
  have pc58 : cur.cpu.pc = start.place.code + 58#64 := by
    simp [gate, scratchGateCPU, Nat.not_lt.mpr enough]
  let at58 := reviewed 58
  obtain ⟨span, step58, spanCPU, spanRAM⟩ := registerAt entry cur (site := at58) rfl rfl pc58 rfl rfl rfl
    (retireStackArgument cur.machine cur.cpu cur.registers 3 11 20 rfl)
  have pc60 : span.cpu.pc = start.place.code + 60#64 := by
    simp [spanCPU, CPU.advance, CPU.put, pc58, BitVec.add_assoc]
  have target : span.cpu.pc + ((-124 : BitVec 21).signExtend 64) = sizeBase start.place.code := by
    have displacement : 60#64 + ((-124 : BitVec 21).signExtend 64) = -64#64 := by decide +kernel
    rw [pc60, BitVec.add_assoc, displacement]
    exact (BitVec.sub_eq_add_neg _ _).symm
  have aligned := Snappy.ReadLength.RISCV64.pcEven_of_mod (sizeBaseEven entry)
  rw [← target] at aligned
  let at60 := reviewed 60
  obtain ⟨callee, step60, calleeCPU, calleeRAM⟩ := registerAt entry span (site := at60)
    rfl rfl pc60 rfl rfl rfl (callRegisters entry span (-124) aligned)
  have countFields := scratchGateRegisters entry
  have calleePC : callee.cpu.pc = sizeBase start.place.code := by
    rw [calleeCPU]
    exact target
  have calleeInput : callee.cpu.reg 10 = start.place.input.base := by
    have restored : cur.cpu.gprs 10#5 = start.place.input.base := by
      have r : cur.cpu.reg 10#5 = start.place.input.base := by rw [gate]; exact countFields.2
      simpa [CPU.reg] using r
    simp [calleeCPU, spanCPU, CPU.advance, CPU.put, CPU.reg, restored]
  have calleeOutput : callee.cpu.reg 11 = start.place.stackAt 80 := by
    have sp : cur.cpu.gprs 2#5 = start.place.stackBase := by
      have r : cur.cpu.reg 2#5 = start.place.stackBase := by rw [gate]; exact countFields.1.stack
      simpa [CPU.reg] using r
    simp [calleeCPU, spanCPU, CPU.advance, CPU.put, CPU.reg, Placement.stackAt, sp,
      Snappy.GetUncompressedLength.RISCV64.stackArgImmediate]
  have calleeLink : callee.cpu.reg 1 = start.place.code + 64 := by
    simp [calleeCPU, CPU.advance, CPU.put, CPU.reg, pc60, BitVec.add_assoc]
  obtain ⟨after, replay, pc, keeps, _, memory⟩ :=
    sizing entry callee calleePC calleeInput calleeOutput calleeLink count
  have actualRegs : SuccessRegisters start.place cur.cpu := by rw [gate]; exact countFields.1
  have registerEffects (r : Reg) (one : r ≠ 1) (two : r ≠ 11) (five : r ≠ 5)
      (six : r ≠ 6) (ten : r ≠ 10) (twelve : r ≠ 12) :
      after.cpu.reg r = cur.cpu.reg r := by
    rw [keeps r five six ten twelve, calleeCPU, spanCPU]
    have ra : r ≠ 1#5 := one
    have arg : r ≠ 11#5 := two
    by_cases zero : r = 0#5
    · subst r
      simp [CPU.reg]
    · simp [CPU.advance, CPU.reg, CPU.put, ra, arg, zero]
  have tally : (Snappy.CompressSize.RISCV64.countWord callee.memory callee.cpu).toNat = start.place.bytes.length := by
    unfold Snappy.CompressSize.RISCV64.countWord Snappy.CompressSize.RISCV64.countAddress
    rw [calleeInput]
    exact (congrArg BitVec.toNat (inputWord entry callee 16 (by decide))).trans entry.inputHeader.2.2
  have traceActual : ((Snappy.CompressSize.RISCV64.linkedSites callee.memory callee.cpu).map (Size.event start.place)) =
      sizingSuccessTrace start.place := by
    unfold Snappy.CompressSize.RISCV64.linkedSites sizingSuccessTrace
    rw [tally, ite_eq_right (Nat.not_le.mpr count)]
    simp only [List.append_assoc]
  refine ⟨after, .next (.wrapper step58) (.next (.wrapper step60) (traceActual ▸ replay)), pc, ?_, ?_, ?_⟩
  · exact ⟨(registerEffects 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans actualRegs.stack,
      (registerEffects 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans actualRegs.payload,
      (registerEffects 18 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans actualRegs.count,
      (registerEffects 19 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans actualRegs.scratch,
      (registerEffects 20 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans actualRegs.output⟩
  · intro r stable
    exact registerEffects r (stableApart stable (by decide : (1#5 : Reg) ∈ changedRegisters))
      (stableApart stable (by decide : (11#5 : Reg) ∈ changedRegisters))
      (stableApart stable (by decide : (5#5 : Reg) ∈ changedRegisters))
      (stableApart stable (by decide : (6#5 : Reg) ∈ changedRegisters))
      (stableApart stable (by decide : (10#5 : Reg) ∈ changedRegisters))
      (stableApart stable (by decide : (12#5 : Reg) ∈ changedRegisters))
  · rw [memory, calleeRAM, spanRAM]
    rfl

end Snappy.Compress.RISCV64

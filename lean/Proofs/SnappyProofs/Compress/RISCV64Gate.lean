import SnappyProofs.Compress.RISCV64Front

noncomputable section

set_option maxRecDepth 8000
set_option maxHeartbeats 4000000

namespace Snappy.Compress.RISCV64

open LeanRV64D LeanRV64D.Functions SnappyProofs.RISCV64Scalar
open Snappy.ReadLength.RISCV64 (Event Region containsOffset)
open Snappy.GetUncompressedLength.RISCV64 (retireStackArgument)

abbrev acceptedCount (start : Invocation) : Prop := start.place.bytes.length < 2 ^ 32

def countGateCPU (start : Invocation) : CPU :=
  {gateCPU start with pc := start.place.code + (if acceptedCount start then 46 else 194)}

def CountValues (start : Invocation) (cpu : CPU) : Prop :=
  cpu.reg 2 = start.place.stackBase ∧ cpu.reg 9 = start.place.payload.base ∧
  cpu.reg 18 = BitVec.ofNat 64 start.place.bytes.length ∧ cpu.reg 19 = start.place.scratch.base ∧
  cpu.reg 20 = start.place.output.base ∧ cpu.reg 10 = start.place.input.base

theorem exposedRegisters {start : Invocation} {raw : Encoder.Image} (entry : Entry raw start) :
    CountValues start (gateCPU start) := by
  unfold CountValues
  have input : start.view.gprs 10#5 = start.place.input.base := by simpa [CPU.reg] using entry.args.1
  simp [gateCPU, allBitsCPU, outputCPU, scratchCPU, countCPU, pointerCPU, offsetCPU, frameCPU, CPU.advance,
    CPU.put, CPU.reg, Placement.stack, input]

set_option linter.unusedSimpArgs false in
theorem countGate {start : Invocation} {raw : Encoder.Image} (entry : Entry raw start) (cur : Cursor start)
    (gate : cur.cpu = gateCPU start) :
    ∃ after : Cursor start, Encoder.Retirement wrapperImage start.place.code
      (Snappy.ReadLength.RISCV64.site start.place.code 42 4) cur.machine after.machine ∧
      after.cpu = countGateCPU start ∧ after.memory = cur.memory := by
  have place : cur.cpu.pc = start.place.code + 42#64 := by
    simp [gate, gateCPU, allBitsCPU, outputCPU, scratchCPU, countCPU, pointerCPU, offsetCPU,
      frameCPU, CPU.advance, CPU.put, entry.pc, BitVec.add_assoc]
  have target : cur.cpu.pc + (152 : BitVec 13).signExtend 64 = start.place.code + 194#64 := by
    rw [place, BitVec.add_assoc]
    rfl
  let site := reviewed 42
  obtain ⟨after, retired, cpu, mem⟩ := branchAt entry cur (site := site) rfl place 5 18 152 .BLTU
    ⟨rfl, rfl⟩ (evenPC entry target (by decide))
  have event : observed cur.cpu site = Snappy.ReadLength.RISCV64.site start.place.code 42 4 := by
    unfold observed Snappy.ReadLength.RISCV64.site
    rw [place]
    rfl
  refine ⟨after, event ▸ retired, ?_, mem⟩
  have count : (cur.cpu.reg 18).toNat = start.place.bytes.length := by
    have exposed := (exposedRegisters entry).2.2.1
    have range := entry.inputGeometric.2.2.2.2
    rw [gate]
    have eq : (gateCPU start).reg 18 = BitVec.ofNat 64 start.place.bytes.length := exposed
    rw [eq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt range]
  have limit : cur.cpu.reg 5 = 0xffffffff := by
    simp [gate, gateCPU, CPU.advance, CPU.put, CPU.reg]
  have fallthrough : (cur.cpu.advance 4).pc = start.place.code + 46#64 := by
    change cur.cpu.pc + 4#64 = _
    rw [place, BitVec.add_assoc]
    rfl
  rw [cpu, target, fallthrough]
  have choose : branchTaken .BLTU (cur.cpu.reg 5) (cur.cpu.reg 18) = decide (¬acceptedCount start) := by
    unfold branchTaken acceptedCount
    have bound : (cur.cpu.reg 5).toNat = 4294967295 := by
      have fixed : cur.cpu.reg 5 = 0xffffffff := limit
      rw [fixed]
      rfl
    rw [bound, count]
    change decide (4294967295 < start.place.bytes.length) =
      decide (¬start.place.bytes.length < 4294967296)
    by_cases small : start.place.bytes.length < 4294967296
    · have notGreater : ¬4294967295 < start.place.bytes.length := by omega
      simp [small, notGreater]
    · have greater : 4294967295 < start.place.bytes.length := by omega
      simp [small, greater]
  rw [choose]
  by_cases h : acceptedCount start <;> simp [h, countGateCPU, gate]

end Snappy.Compress.RISCV64

import SnappyProofs.FrameCompress.RISCV64GateMemory
import SnappyProofs.FrameCompress.RISCV64ScratchGate
import SnappyProofs.FrameCompress.RISCV64Limit

noncomputable section

set_option maxRecDepth 15000

namespace Snappy.FrameCompress.RISCV64
open LeanRV64D SnappyProofs.RISCV64Scalar
open Snappy.Compress.RISCV64
open Snappy.ReadLength.RISCV64 (Event)

local instance (p : Placement) : Decidable (ProducesOutput p) := by
  unfold ProducesOutput
  infer_instance

def capacityTrace (p : Placement) : List Event :=
  (Snappy.ReadLength.RISCV64.site p.code 0 2 :: (List.range 9).map (frameSaveEvent p)) ++
    frontTrace p ++ scratchGateTrace p ++
    (if p.scratchCapacity < 109272 then [] else linearTrace p.code 50 limitOps ++ outputGateTrace p)

theorem establish_capacity {s : Invocation} {image : Encoder.Image} (entry : Entry image s) :
    ∃ after : Cursor s,
      Path s.place.code (capacityTrace s.place) s.machine after.machine ∧
      after.cpu.pc = s.place.code + (if ProducesOutput s.place then 84#64 else 438#64) ∧
      GateRegisters s.place after.cpu ∧ FixedRegs s.view after.cpu ∧ after.memory = frameMemory s 9 := by
  obtain ⟨frame, prologue, cpu, memory⟩ := frameReplay entry
  obtain ⟨args, input, installed, inputMem⟩ := front entry frame cpu
  have pc36 : args.cpu.pc = s.place.code + 36#64 := by
    simp [installed, outputCPU, scratchCPU, countCPU, pointerCPU, offsetCPU, frameCPU, CPU.advance, CPU.put,
      entry.pc, BitVec.add_assoc]
  have state := installed.symm ▸ outputCPU_facts s
  have fixedArgs : FixedRegs s.view args.cpu := by
    intro r fixed
    have no (n : Reg) (clobbered : ¬FixedReg n) := fixed.ne clobbered
    rw [installed]
    simp [outputCPU, scratchCPU, countCPU, pointerCPU, offsetCPU, frameCPU, CPU.advance, CPU.put, CPU.reg,
      no 0#5 (by decide), no 2#5 (by decide), no 5#5 (by decide), no 9#5 (by decide), no 18#5 (by decide),
      no 19#5 (by decide), no 20#5 (by decide)]
  have scratchBound : (args.memory.read64 s.place.scratch.base).toNat = s.place.scratchCapacity := by
    rw [inputMem, memory, loadScratchValue entry]
    exact Nat.mod_eq_of_lt (by
      have capacity := entry.scratchGeometric.2
      have bound := entry.valid s.place.scratch (by simp)
      unfold Snappy.ReadLength.RISCV64.Region.valid at bound
      have native := entry.native s.place.scratch (by simp)
      unfold NativeExtent at native
      omega)
  obtain ⟨scratch, test, checked, stable, fixedScratch, scratchMem⟩ := scratch_gate entry args pc36 state scratchBound
  have pure : scratch.memory = frameMemory s 9 := scratchMem.trans (inputMem.trans memory)
  have headPath := (prologue.append input).append test
  by_cases small : s.place.scratchCapacity < 109272
  · have refuses : ¬ProducesOutput s.place := fun enough => Nat.not_le_of_lt small enough.1
    exact ⟨scratch, by simpa only [capacityTrace, ite_eq_left small, List.append_nil] using headPath,
      by simpa only [ite_eq_left small, ite_eq_right refuses] using checked, stable, fixedArgs.trans fixedScratch, pure⟩
  · have pc50 : scratch.cpu.pc = s.place.code + 50#64 := by
      simpa only [ite_eq_right small] using checked
    obtain ⟨limit, boundPath, pc66, value, limitRegs, fixedLimit, limitMem⟩ := frameLimit entry scratch pc50 stable
    have outputBound : (limit.memory.read64 s.place.output.base).toNat = s.place.outputCapacity := by
      rw [limitMem, pure, loadOutputValue entry]
      exact Nat.mod_eq_of_lt (by
        have capacity := entry.outputGeometric.2
        have native := entry.native s.place.output (by simp)
        unfold NativeExtent at native
        omega)
    obtain ⟨after, capPath, reached, regs, fixedOutput, capMem⟩ := output_gate entry limit pc66 limitRegs outputBound value
    refine ⟨after, ?_, ?_, regs, ((fixedArgs.trans fixedScratch).trans fixedLimit).trans fixedOutput, capMem.trans (limitMem.trans pure)⟩
    · simpa only [capacityTrace, ite_eq_right small] using headPath.append (boundPath.append capPath)
    · rw [reached]
      by_cases cap : s.place.outputCapacity < requiredCapacity s.place
      · have refuses : ¬ProducesOutput s.place := fun enough => Nat.not_le_of_lt cap enough.2
        simp only [ite_eq_left cap, ite_eq_right refuses]
      · have enough : ProducesOutput s.place := ⟨Nat.le_of_not_gt small, Nat.le_of_not_gt cap⟩
        simp only [ite_eq_right cap, ite_eq_left enough]

end Snappy.FrameCompress.RISCV64

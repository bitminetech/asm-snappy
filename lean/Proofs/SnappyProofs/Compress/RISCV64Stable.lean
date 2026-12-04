import SnappyProofs.Compress.RISCV64Workspace
import SnappyProofs.Compress.RISCV64PlacementRegs

noncomputable section

set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false

namespace Snappy.Compress.RISCV64

open SnappyProofs.RISCV64Scalar

theorem countGateStable (start : Invocation) : Untouched start.view (countGateCPU start) := by
  intro r stable
  have h0 := stableApart stable (by decide : (0#5 : Reg) ∈ changedRegisters)
  have h2 := stableApart stable (by decide : (2#5 : Reg) ∈ changedRegisters)
  have h5 := stableApart stable (by decide : (5#5 : Reg) ∈ changedRegisters)
  have h9 := stableApart stable (by decide : (9#5 : Reg) ∈ changedRegisters)
  have h18 := stableApart stable (by decide : (18#5 : Reg) ∈ changedRegisters)
  have h19 := stableApart stable (by decide : (19#5 : Reg) ∈ changedRegisters)
  have h20 := stableApart stable (by decide : (20#5 : Reg) ∈ changedRegisters)
  simp [countGateCPU, gateCPU, allBitsCPU, outputCPU, scratchCPU, countCPU, pointerCPU, offsetCPU, frameCPU,
    CPU.advance, CPU.reg, CPU.put, h0, h2, h5, h9, h18, h19, h20]

theorem scratchGateStable (start : Invocation) : Untouched start.view (scratchGateCPU start) := by
  apply (countGateStable start).trans
  intro r stable
  have h0 := stableApart stable (by decide : (0#5 : Reg) ∈ changedRegisters)
  have h5 := stableApart stable (by decide : (5#5 : Reg) ∈ changedRegisters)
  have h6 := stableApart stable (by decide : (6#5 : Reg) ∈ changedRegisters)
  simp [scratchGateCPU, scratchThresholdCPU, scratchUpperCPU, scratchLoadCPU, CPU.advance, CPU.reg, CPU.put, h0, h5, h6]

theorem stableNotSaved {r : Reg} (fixed : StableRegister r) : r ∉ preservedWords := by
  intro saved
  have included : ∀ r : Reg, r ∈ preservedWords → r ∈ changedRegisters := by decide +kernel
  exact stableApart fixed (included r saved) rfl

abbrev encoderABIClass (r : Reg) : Prop := (r = 2#5 ∨ r ∈ preservedWords) ∨ StableRegister r

theorem encoderABIClass_of_preserved {r : Reg} (saved : Encoder.Preserved r) : encoderABIClass r := by
  have checked : ∀ r : Reg, (r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 8 ∨ r = 9 ∨ 18 ≤ r.toNat ∧ r.toNat ≤ 27) →
      encoderABIClass r := by decide +kernel
  exact checked r saved

end Snappy.Compress.RISCV64

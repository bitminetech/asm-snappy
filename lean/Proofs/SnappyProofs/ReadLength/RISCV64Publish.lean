import SnappyProofs.ReadLength.RISCV64Epilogue

noncomputable section

namespace Snappy.ReadLength.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 SnappyProofs.RISCV64Scalar

def storeValueSlot : Slot := (2, .C_SD (0, .Cregidx 3, .Cregidx 6))
def storeCountSlot : Slot := (4, .STORE (8, .Regidx 16, .Regidx 11, 8))

/-- On reaching the success epilogue, exactly the two length-record
words are published, in value/count order. -/
theorem publishRun (m : RegisterMachine) (s : CPU) (memory : Memory)
    (regs : RegistersAgree m s) (ram : RAMAgrees memory m)
    (valueGrant : WriteGrant memory (seeded m s 2) (s.reg 11#5) 8)
    (countGrant : ∀ t,
      RegistersAgree t (s.advance 2) → SystemRegistersAgree m t →
      RAMAgrees (memory.write64 (s.reg 11#5) (s.reg 14#5)) t →
      WriteGrant (memory.write64 (s.reg 11#5) (s.reg 14#5))
        (seeded t (s.advance 2) 4) (s.reg 11#5 + 8#64) 8) :
    ∃ out, DecodedPath [storeValueSlot, storeCountSlot] m out ∧
      RegistersAgree out (s.advance 6) ∧
      RAMAgrees ((memory.write64 (s.reg 11#5) (s.reg 14#5)).write64
        (s.reg 11#5 + 8#64) (s.reg 16#5)) out ∧ SystemRegistersAgree m out := by
  let firstMemory := memory.write64 (s.reg 11#5) (s.reg 14#5)
  let av := s.advance 2
  have zero : (0 : BitVec 12).signExtend 64 = 0#64 := by decide +kernel
  have eight : (8 : BitVec 12).signExtend 64 = 8#64 := by decide +kernel
  have firstGrant : WriteGrant memory (seeded m s 2) (s.reg 11#5 + (0 : BitVec 12).signExtend 64)
      Width.double.bytes := by
    rw [zero, BitVec.add_zero]
    exact valueGrant
  have first := storeRun m s memory regs ram .double 11#5 14#5 0 storeValueSlot.2 2
    (.inr ⟨rfl, fun _ => rfl⟩) firstGrant
  rw [zero, BitVec.add_zero] at first
  obtain ⟨a, ap, aRegs, aRAM, aEnv, _⟩ := first
  have secondGrant : WriteGrant firstMemory (seeded a av 4) (av.reg 11#5 + (8 : BitVec 12).signExtend 64)
      Width.double.bytes := by
    change WriteGrant firstMemory (seeded a av 4)
      (s.reg 11#5 + (8 : BitVec 12).signExtend 64) Width.double.bytes
    rw [eight]
    exact countGrant a aRegs aEnv aRAM
  have second := storeRun a av firstMemory aRegs aRAM .double 11#5 16#5 8 storeCountSlot.2 4
    (.inl ⟨rfl, rfl⟩) secondGrant
  rw [eight] at second
  obtain ⟨b, bp, bRegs, bRAM, bEnv, _⟩ := second
  have combined : av.advance 4 = s.advance 6 := by
    simp [av, CPU.advance, BitVec.add_assoc]
  refine ⟨b, ap.append bp, ?_, bRAM, aEnv.trans bEnv⟩
  rw [← combined]
  exact bRegs

end Snappy.ReadLength.RISCV64

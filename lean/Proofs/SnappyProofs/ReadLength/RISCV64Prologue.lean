import SnappyProofs.ReadLength.RISCV64Entry

noncomputable section

namespace Snappy.ReadLength.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 SnappyProofs.RISCV64Scalar

def descriptorSlots : List Slot :=
  [(2, .C_LD (0, .Cregidx 2, .Cregidx 4)), (2, .C_LD (1, .Cregidx 2, .Cregidx 5))]

/-- The model loads a separate pointer and count, then clears all three
length-accumulator registers. Both descriptor accesses use the configured
ordinary RAM and respect its external read permissions. -/
theorem prologueRun (m : RegisterMachine) (s : CPU) (memory : Memory)
    (regs : RegistersAgree m s) (ram : RAMAgrees memory m)
    (startGrant : ReadGrant memory (seeded m s 2) (s.reg 10#5) 8)
    (countGrant :
      let pointer := memory.read64 (s.reg 10#5)
      let first := afterWrite m s 2 12 pointer
      let firstView := afterWriteView s 2 12 pointer
      ReadGrant memory (seeded first firstView 2) (s.reg 10#5 + 8#64) 8) :
    ∃ t v, DecodedPath (descriptorSlots ++ setupSlots) m t ∧ RegistersAgree t v ∧
      t.mem = m.mem ∧ RAMAgrees memory t ∧ SystemRegistersAgree m t ∧
      v.pc = s.pc + 10#64 ∧ v.reg 12#5 = memory.read64 (s.reg 10#5) ∧
      v.reg 13#5 = memory.read64 (s.reg 10#5 + 8#64) ∧
      v.reg 14#5 = 0 ∧ v.reg 15#5 = 0 ∧ v.reg 16#5 = 0 ∧
      v.reg 11#5 = s.reg 11#5 ∧ v.reg 1#5 = s.reg 1#5 := by
  let pointer := memory.read64 (s.reg 10#5)
  let first := afterWrite m s 2 12 pointer
  let av := afterWriteView s 2 12 pointer
  let count := memory.read64 (s.reg 10#5 + 8#64)
  let second := afterWrite first av 2 13 count
  let bv := afterWriteView av 2 13 count
  have zeroExtend : (0 : BitVec 12).signExtend 64 = 0#64 := by decide +kernel
  have eightExtend : (8 : BitVec 12).signExtend 64 = 8#64 := by decide +kernel
  have aGrant : ReadGrant memory (seeded m s 2) (s.reg 10 + (0 : BitVec 12).signExtend 64) Width.double.bytes := by
    rw [zeroExtend, BitVec.add_zero]
    exact startGrant
  have aStep := loadRun m s memory regs ram .double 10 12 0 (.C_LD (0, .Cregidx 2, .Cregidx 4)) 2
    (.inr ⟨rfl, fun _ => rfl⟩) aGrant
  rw [zeroExtend, BitVec.add_zero] at aStep
  obtain ⟨aPath, aAgree, aRam, aMem, aSystem⟩ := aStep
  change DecodedPath _ m first at aPath
  change RegistersAgree first av at aAgree
  have arg : av.reg 10 = s.reg 10 := by
    simp (config := { decide := true }) [av, afterWriteView, CPU.reg, CPU.put]
  have bGrant : ReadGrant memory (seeded first av 2) (av.reg 10 + (8 : BitVec 12).signExtend 64)
      Width.double.bytes := by
    rw [arg, eightExtend]
    exact countGrant
  have bStep := loadRun first av memory aAgree aRam .double 10 13 8 (.C_LD (1, .Cregidx 2, .Cregidx 5)) 2
    (.inr ⟨rfl, fun _ => rfl⟩) bGrant
  rw [arg, eightExtend] at bStep
  obtain ⟨bPath, bAgree, _, bMem, bSystem⟩ := bStep
  change DecodedPath _ first second at bPath
  change RegistersAgree second bv at bAgree
  obtain ⟨t, v, initPath, agrees, mem, system, pc, s14, s15, s16, s12, s13, s11, s1⟩ :=
    setupRun second bv bAgree
  have sameMem : t.mem = m.mem := mem.trans (bMem.trans aMem)
  have remains : RAMAgrees memory t := by
    intro a h
    rw [sameMem]
    exact ram a h
  have head := aPath.append bPath
  refine ⟨t, v, head.append initPath, agrees, sameMem, remains, aSystem.trans (bSystem.trans system),
    ?_, ?_, ?_, s14, s15, s16, ?_, ?_⟩
  · rw [pc]
    simp [bv, av, afterWriteView, BitVec.add_assoc]
  · change v.reg 12#5 = bv.reg 12#5 at s12
    rw [s12]
    simp (config := { decide := true }) [bv, av, afterWriteView, CPU.reg, CPU.put, pointer]
  · change v.reg 13#5 = bv.reg 13#5 at s13
    rw [s13]
    simp (config := { decide := true }) [bv, afterWriteView, CPU.reg, CPU.put, count]
  · change v.reg 11#5 = bv.reg 11#5 at s11
    rw [s11]
    simp (config := { decide := true }) [bv, av, afterWriteView, CPU.reg, CPU.put]
  · change v.reg 1#5 = bv.reg 1#5 at s1
    rw [s1]
    simp (config := { decide := true }) [bv, av, afterWriteView, CPU.reg, CPU.put]

end Snappy.ReadLength.RISCV64

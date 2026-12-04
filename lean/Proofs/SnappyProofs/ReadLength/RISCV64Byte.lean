import SnappyProofs.ReadLength.RISCV64Entry
import SnappyProofs.ReadLength.RISCV64Guards

noncomputable section

namespace Snappy.ReadLength.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 SnappyProofs.RISCV64Scalar

def addAddressSlot : Slot := (4, .RTYPE (.Regidx 16, .Regidx 12, .Regidx 5, .ADD))
def loadByteSlot : Slot := (4, .LOAD (0, .Regidx 5, .Regidx 17, true, 1))

def byteAddress (s : CPU) : Addr := s.reg 12#5 + s.reg 16#5
def addressState (m : RegisterMachine) (s : CPU) : RegisterMachine := afterWrite m s 4 5 (byteAddress s)
def addressView (s : CPU) : CPU := afterWriteView s 4 5 (byteAddress s)

def byteValue (memory : Memory) (s : CPU) : Addr := (memory.read8 (byteAddress s)).setWidth 64

/-- Add the cursor to the loaded span pointer, then retire Sail's unsigned
byte access. The caller supplies the ordinary RAM read grant for that byte. -/
theorem readByteRun (m : RegisterMachine) (s : CPU) (memory : Memory)
    (regs : RegistersAgree m s) (ram : RAMAgrees memory m)
    (grant : ReadGrant memory (seeded (addressState m s) (addressView s) 4) (byteAddress s) 1) :
    ∃ t v, DecodedPath [addAddressSlot, loadByteSlot] m t ∧ RegistersAgree t v ∧
      t.mem = m.mem ∧ SystemRegistersAgree m t ∧ v.pc = s.pc + 8#64 ∧
      v.reg 17#5 = byteValue memory s ∧ v.reg 14#5 = s.reg 14#5 ∧
      v.reg 15#5 = s.reg 15#5 ∧ v.reg 16#5 = s.reg 16#5 ∧
      v.reg 12#5 = s.reg 12#5 ∧ v.reg 13#5 = s.reg 13#5 ∧
      v.reg 11#5 = s.reg 11#5 ∧ v.reg 1#5 = s.reg 1#5 := by
  let a := addressState m s
  let av := addressView s
  have regs' : RegistersAgree a av := afterWrite_agrees regs 4 5 (byteAddress s)
  have unchanged : a.mem = m.mem := afterWrite_mem m s 4 5 (byteAddress s)
  have ram' : RAMAgrees memory a := by
    intro i mapped
    rw [unchanged]
    exact ram i mapped
  have actualAddress : av.reg 5#5 = byteAddress s := by
    simp (config := { decide := true }) [av, addressView, afterWriteView, CPU.reg, CPU.put]
  have zero : (0 : BitVec 12).signExtend 64 = 0#64 := by decide +kernel
  have correctGrant : ReadGrant memory (seeded a av 4) (av.reg 5#5 + (0 : BitVec 12).signExtend 64) Width.byte.bytes := by
    rw [actualAddress, zero, BitVec.add_zero]
    exact grant
  have fetchedByte := loadRun a av memory regs' ram' .byte 5#5 17#5 0 loadByteSlot.2 4
    (.inl ⟨rfl, rfl⟩) correctGrant
  rw [actualAddress, zero, BitVec.add_zero] at fetchedByte
  obtain ⟨path, agree, _, mem, system⟩ := fetchedByte
  let t := afterWrite a av 4 17 (byteValue memory s)
  let v := afterWriteView av 4 17 (byteValue memory s)
  have add := retireRTYPE m s regs 5#5 12#5 16#5 .ADD
  refine ⟨t, v, .step add path, agree, mem.trans unchanged, ?_, ?_⟩
  · exact (afterWrite_system m s 4 5 (byteAddress s)).trans system
  · simp (config := { decide := true }) [v, av, addressView, afterWriteView, CPU.reg, CPU.put, BitVec.add_assoc]

end Snappy.ReadLength.RISCV64

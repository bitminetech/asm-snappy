import SnappyProofs.RISCV64Memory
import SnappyProofs.ReadLength.RISCV64Arithmetic

noncomputable section

namespace Snappy.ReadLength.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 SnappyProofs.RISCV64Scalar

def seeded (m : RegisterMachine) (s : CPU) (bytes : Nat) : RegisterMachine :=
  setNextPC m (s.pc + BitVec.ofNat 64 bytes)

/-- Permissions and machine attributes for one ordinary data read. -/
structure ReadGrant (memory : Memory) (m : RegisterMachine) (a : Addr) (width : Nat) : Prop where
  bare : BareMachine m
  data : ScalarDataRAM m a width
  physical : PhysicalRAM m a width (.Load .Data)
  ordinary : (within_mmio_readable (.Physaddr a) width).run m = .ok false m
  accessible : memory.canRead a width = true

/-- The resolved destination is ordinary writable RAM. -/
structure WriteGrant (memory : Memory) (m : RegisterMachine) (a : Addr) (width : Nat) : Prop where
  bare : BareMachine m
  data : ScalarDataRAM m a width
  physical : PhysicalRAM m a width (.Store .Data)
  ordinary : (within_mmio_writable (.Physaddr a) width).run m = .ok false m
  accessible : memory.canWrite a width = true

def expands (ins normal : instruction) (bytes : Nat) : Prop :=
  (bytes = 4 ∧ ins = normal) ∨
  (bytes = 2 ∧ ∀ m, (executeSupported ins).run m = .ok (.ExecuteAs normal) m)

theorem loadRun (m : RegisterMachine) (s : CPU) (memory : Memory)
    (regs : RegistersAgree m s) (ram : RAMAgrees memory m) (width : Width)
    (rs dst : Reg) (imm : BitVec 12) (ins : instruction) (bytes : Nat)
    (shape : expands ins (.LOAD (imm, .Regidx rs, .Regidx dst, width == .byte, width.bytes)) bytes)
    (grant : ReadGrant memory (seeded m s bytes) (s.reg rs + imm.signExtend 64) width.bytes) :
    let value := width.load memory (s.reg rs + imm.signExtend 64)
    let t := afterWrite m s bytes dst value
    DecodedPath [(bytes, ins)] m t ∧ RegistersAgree t (afterWriteView s bytes dst value) ∧
      RAMAgrees memory t ∧ t.mem = m.mem ∧ SystemRegistersAgree m t := by
  dsimp only
  let next := s.pc + BitVec.ofNat 64 bytes
  let t := seeded m s bytes
  let value := width.load memory (s.reg rs + imm.signExtend 64)
  let updated := writeGpr t dst value
  have seededRAM : RAMAgrees memory t := ram
  have handler := execute_LOAD_RAM t s memory rs dst imm width grant.bare (regs.next next)
    seededRAM grant.data grant.physical grant.ordinary grant.accessible
  have nextPC : updated.regs.get? .nextPC = some next := by
    simp [updated, t, seeded, next, setNextPC]
  have ran : (retireScalar bytes ins).run m = .ok true (setPC updated next) := by
    rcases shape with ⟨_, plain⟩ | ⟨_, compressed⟩
    · rw [plain]
      exact run_retireScalar _ _ _ regs _ _ _ handler nextPC
    · exact run_retireScalar_expanded _ _ _ regs _ _ _ _ (compressed t) handler nextPC
  have mem : (setPC updated next).mem = m.mem := by simp [updated, t, seeded]
  refine ⟨.step ran (.refl _), afterWrite_agrees regs _ _ _, ?_, mem, ?_⟩
  · intro a h
    change (setPC updated next).mem.get? a.toNat = some (memory.read8 a)
    rw [mem]
    exact ram a h
  · exact (SystemRegistersAgree.setNextPC m next).trans
      ((SystemRegistersAgree.writeGpr t dst value).trans (SystemRegistersAgree.setPC updated next))

/-- Raw Sail RAM is unchanged outside the addresses of this write. -/
def StoreFrame (start finish : RegisterMachine) (address : Addr) (width : Nat) : Prop :=
  ∀ i : Nat, (i < address.toNat ∨ address.toNat + width ≤ i) →
    finish.mem.get? i = start.mem.get? i

theorem storeRun (m : RegisterMachine) (s : CPU) (memory : Memory)
    (regs : RegistersAgree m s) (ram : RAMAgrees memory m) (width : Width)
    (rs src : Reg) (imm : BitVec 12) (ins : instruction) (bytes : Nat)
    (shape : expands ins (.STORE (imm, .Regidx src, .Regidx rs, width.bytes)) bytes)
    (grant : WriteGrant memory (seeded m s bytes) (s.reg rs + imm.signExtend 64) width.bytes) :
    ∃ t, DecodedPath [(bytes, ins)] m t ∧ RegistersAgree t (s.advance bytes) ∧
      RAMAgrees (width.store memory (s.reg rs + imm.signExtend 64) (s.reg src)) t ∧
      SystemRegistersAgree m t ∧ StoreFrame m t (s.reg rs + imm.signExtend 64) width.bytes := by
  let next := s.pc + BitVec.ofNat 64 bytes
  let t := seeded m s bytes
  have seededRAM : RAMAgrees memory t := ram
  obtain ⟨updated, handler, sameRegs, data⟩ :=
    execute_STORE_RAM t s memory rs src imm width grant.bare (regs.next next)
      seededRAM grant.data grant.physical grant.ordinary
  have nextPC : updated.regs.get? .nextPC = some next := by
    rw [sameRegs]
    simp [t, seeded, next, setNextPC]
  have ran : (retireScalar bytes ins).run m = .ok true (setPC updated next) := by
    rcases shape with ⟨_, plain⟩ | ⟨_, compressed⟩
    · rw [plain]
      exact run_retireScalar _ _ _ regs _ _ _ handler nextPC
    · exact run_retireScalar_expanded _ _ _ regs _ _ _ _ (compressed t) handler nextPC
  have agreed : RegistersAgree updated s := by
    have seededRegs := regs.next next
    constructor
    · rw [sameRegs]
      exact seededRegs.pc
    · intro r
      unfold readGpr
      rw [sameRegs]
      exact seededRegs.gprs r
  refine ⟨setPC updated next, .step ran (.refl _), agreed.setPC _, data, ?_, ?_⟩
  have system : SystemRegistersAgree t updated := fun r _ => congrArg (·.get? r) sameRegs
  · exact (SystemRegistersAgree.setNextPC m next).trans
      (system.trans (SystemRegistersAgree.setPC updated next))
  · let a := s.reg rs + imm.signExtend 64
    let patch := storeBytes a ((s.reg src).setWidth (8 * width.bytes))
    have raw := execute_STORE_RAM_exact t s rs src imm width grant.bare (regs.next next)
      grant.data grant.physical grant.ordinary
    have put : updated = putByteList t patch := (EStateM.Result.ok.inj (handler.symm.trans raw)).2
    intro i away
    change updated.mem.get? i = t.mem.get? i
    rw [put]
    apply putByteList_lookup_outside
    intro pair inPatch same
    obtain ⟨j, picked⟩ := List.mem_ofFn.mp inPatch
    have loc := congrArg Prod.fst picked
    change a.toNat + j.val = pair.1 at loc
    have small := j.isLt
    change i < a.toNat ∨ a.toNat + width.bytes ≤ i at away
    omega

end Snappy.ReadLength.RISCV64

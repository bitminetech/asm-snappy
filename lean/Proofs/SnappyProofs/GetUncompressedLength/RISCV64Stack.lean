import SnappyProofs.Crc32c.RISCV64Loads
import SnappyProofs.Crc32c.RISCV64Policy
import SnappyProofs.ARM64Memory

noncomputable section

namespace Snappy.GetUncompressedLength.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 SnappyProofs.RISCV64Scalar
open Snappy.Crc32c.RISCV64 (LoadGrant StoreGrant)

def stackImmediate (slot : BitVec 6) : BitVec 12 := (slot ++ 0#3).setWidth 12
def stackAddress (s : CPU) (slot : BitVec 6) : Addr := s.reg 2 + (stackImmediate slot).signExtend 64

theorem retireStackAdjust (m : RegisterMachine) (s : CPU) (view : RegistersAgree m s) (delta : BitVec 6) :
    let imm := (delta ++ 0#4).signExtend 12
    RegisterRetires m 2 (.C_ADDI16SP delta) ((s.put 2 (s.reg 2 + imm.signExtend 64)).advance 2) := by
  dsimp only
  apply retire_expanded_register_write m s view 2 _ (.ITYPE ((delta ++ 0#4).signExtend 12, .Regidx 2, .Regidx 2, .ADDI))
  · rfl
  · exact run_ITYPE _ s (view.next (s.advance 2).pc) 2 2 ((delta ++ 0#4).signExtend 12) .ADDI

theorem retireStackLoad (m : RegisterMachine) (s : CPU) (memory : Memory) (view : RegistersAgree m s)
    (ram : RAMAgrees memory m) (slot : BitVec 6) (dst : Reg)
    (bare : BareMachine (setNextPC m (s.advance 2).pc))
    (grant : LoadGrant (setNextPC m (s.advance 2).pc) memory (stackAddress s slot) 8) :
    RegisterRetires m 2 (.C_LDSP (slot, .Regidx dst))
      ((s.put dst (memory.read64 (stackAddress s slot))).advance 2) := by
  apply retire_expanded_register_write m s view 2 _ (.LOAD (stackImmediate slot, .Regidx 2, .Regidx dst, false, 8))
  · rfl
  · exact execute_LOAD_RAM _ s memory 2 dst (stackImmediate slot) .double bare (view.next (s.advance 2).pc)
      ram grant.ordinary grant.physical grant.mmio grant.read

def savedStackMachine (m : RegisterMachine) (s : CPU) (slot : BitVec 6) (src : Reg) : RegisterMachine :=
  let next := (s.advance 2).pc
  setPC (putByteList (setNextPC m next) (storeBytes (n := 8) (stackAddress s slot) (s.reg src))) next

theorem savedStackMachine_frame (m : RegisterMachine) (s : CPU) (slot : BitVec 6) (src : Reg)
    (a : Nat) (outside : a < (stackAddress s slot).toNat ∨ (stackAddress s slot).toNat + 8 ≤ a) :
    (savedStackMachine m s slot src).mem.get? a = m.mem.get? a := by
  let seed := setNextPC m (s.advance 2).pc
  change (putByteList seed (storeBytes (n := 8) (stackAddress s slot) (s.reg src))).mem.get? a = seed.mem.get? a
  apply putByteList_lookup_outside
  intro pair member
  rw [storeBytes, List.mem_ofFn] at member
  obtain ⟨offset, rfl⟩ := member
  have small := offset.isLt
  rcases outside with before | after <;> omega

theorem retireStackStore (m : RegisterMachine) (s : CPU) (memory : Memory) (view : RegistersAgree m s)
    (ram : RAMAgrees memory m) (slot : BitVec 6) (src : Reg)
    (bare : BareMachine (setNextPC m (s.advance 2).pc))
    (grant : StoreGrant (setNextPC m (s.advance 2).pc) (stackAddress s slot) 8) :
    let final := savedStackMachine m s slot src
    (retireScalar 2 (.C_SDSP (slot, .Regidx src))).run m = .ok true final ∧
    RegistersAgree final (s.advance 2) ∧ RAMAgrees (memory.write64 (stackAddress s slot) (s.reg src)) final ∧
    SystemRegistersAgree m final := by
  let next := (s.advance 2).pc
  let seeded := setNextPC m next
  let stored := putByteList seeded (storeBytes (n := 8) (stackAddress s slot) (s.reg src))
  let expanded := instruction.STORE (stackImmediate slot, .Regidx src, .Regidx 2, 8)
  have redirect : (executeSupported (.C_SDSP (slot, .Regidx src))).run seeded = .ok (.ExecuteAs expanded) seeded := rfl
  have action : (executeSupported expanded).run seeded = .ok (.Retire_Success ()) stored :=
    execute_STORE_RAM_exact seeded s 2 src (stackImmediate slot) .double bare (view.next next)
      grant.ordinary grant.physical grant.mmio
  have regs : stored.regs = seeded.regs := putByteList_regs _ _
  have nextPC : stored.regs.get? .nextPC = some next := by
    rw [regs]
    exact lookup_setNextPC m next
  have projected : RegistersAgree stored s := by
    have intermediate := view.next next
    exact ⟨by rw [regs]; exact intermediate.pc, fun r => by simpa only [readGpr, regs] using intermediate.gprs r⟩
  have written : RAMAgrees (memory.write64 (stackAddress s slot) (s.reg src)) stored := by
    rw [← writeByteList_store_eight memory (stackAddress s slot) (s.reg src)]
    exact storeBytes_agrees memory seeded (stackAddress s slot) 8 (s.reg src) ram grant.physical.inRange
  have ordinary : SystemRegistersAgree seeded stored := fun r _ => by rw [regs]
  exact ⟨run_retireScalar_expanded m stored s view 2 _ expanded next redirect action nextPC,
    projected.setPC next, written, (SystemRegistersAgree.setNextPC m next).trans
      (ordinary.trans (SystemRegistersAgree.setPC stored next))⟩

end Snappy.GetUncompressedLength.RISCV64

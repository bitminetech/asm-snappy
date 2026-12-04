import SnappyProofs.FrameUncompress.RISCV64CallRows
import SnappyProofs.GetUncompressedLength.RISCV64Transfers
import SnappyProofs.Uncompress.RISCV64Branches

noncomputable section

namespace Snappy.FrameUncompress.RISCV64

open LeanRV64D LeanRV64D.Functions SnappyProofs.RISCV64Scalar
open Snappy.ReadLength.RISCV64 (site)
open Snappy.GetUncompressedLength.RISCV64 (retireStackArgument stackArgImmediate retireAdd)

theorem compressedAddRegisters {start : Invocation} (entry : Entry start) (before : Cursor start)
    {offset : Nat} (dst src : Reg) (row : AtRow offset 2 (.C_ADD (.Regidx dst, .Regidx src)))
    (pc : before.cpu.pc = start.place.code + BitVec.ofNat 64 offset) :
    ∃ after : Cursor start, Retires start.place.code (site start.place.code offset 2) before.machine after.machine ∧
      after.cpu = (before.cpu.put dst (before.cpu.reg dst + before.cpu.reg src)).advance 2 ∧ after.memory = before.memory :=
  registerRow entry before row pc (retireAdd before.machine before.cpu before.registers dst src) rfl

theorem stackArgRow {start : Invocation} (entry : Entry start) (before : Cursor start)
    {offset : Nat} (encoded : BitVec 3) (dst : Reg) (imm : BitVec 8)
    (row : AtRow offset 2 (.C_ADDI4SPN (.Cregidx encoded, imm)))
    (pc : before.cpu.pc = start.place.code + BitVec.ofNat 64 offset)
    (register : creg2reg_idx (.Cregidx encoded) = .Regidx dst) :
    ∃ after : Cursor start, Retires start.place.code (site start.place.code offset 2) before.machine after.machine ∧
      after.cpu = (before.cpu.put dst (before.cpu.reg 2 + (stackArgImmediate imm).signExtend 64)).advance 2 ∧
      after.memory = before.memory :=
  registerRow entry before row pc (retireStackArgument before.machine before.cpu before.registers encoded dst imm register) rfl

private theorem retireLimit (m : RegisterMachine) (s : CPU) (view : RegistersAgree m s) :
    RegisterRetires m 2 (.C_LUI (16, .Regidx 5)) ((s.put 5 65536).advance 2) := by
  apply retire_expanded_register_write m s view 2 _ (.UTYPE (16, .Regidx 5, .LUI))
  · rfl
  · have run (machine : RegisterMachine) :
        (execute_UTYPE 16 (.Regidx 5) .LUI).run machine =
          .ok (.Retire_Success ()) (writeGpr machine 5 65536) := by
        simp only [execute_UTYPE, run_bind, run_pure, run_writeGpr, RETIRE_SUCCESS]
        rfl
    exact run _

theorem limitRow {start : Invocation} (entry : Entry start) (before : Cursor start)
    {offset : Nat} (row : AtRow offset 2 (.C_LUI (16, .Regidx 5)))
    (pc : before.cpu.pc = start.place.code + BitVec.ofNat 64 offset) :
    ∃ after : Cursor start, Retires start.place.code (site start.place.code offset 2) before.machine after.machine ∧
      after.cpu = (before.cpu.put 5 65536).advance 2 ∧ after.memory = before.memory :=
  registerRow entry before row pc (retireLimit before.machine before.cpu
    before.registers) rfl

theorem statusBranch {start : Invocation} (entry : Entry start) (before : Cursor start)
    {offset target : Nat} (imm : BitVec 8) (row : AtRow offset 2 (.C_BNEZ (imm, .Cregidx 2)))
    (pc : before.cpu.pc = start.place.code + BitVec.ofNat 64 offset)
    (lands : BitVec.ofNat 64 offset + ((imm ++ 0#1).signExtend 13).signExtend 64 = BitVec.ofNat 64 target)
    (even : target % 2 = 0)
    (expanded : (executeSupported (.C_BNEZ (imm, .Cregidx 2))).run (setNextPC before.machine (before.cpu.advance 2).pc) =
      .ok (.ExecuteAs (.BTYPE ((imm ++ 0#1).signExtend 13, .Regidx 0, .Regidx 10, .BNE)))
        (setNextPC before.machine (before.cpu.advance 2).pc)) :
    let next := start.place.code + BitVec.ofNat 64 (if before.cpu.reg 10#5 = 0#64 then offset + 2 else target)
    ∃ after : Cursor start, Retires start.place.code (site start.place.code offset 2) before.machine after.machine ∧
      after.cpu = {before.cpu with pc := next} ∧
      after.memory = before.memory := by
  have branch : before.cpu.pc + ((imm ++ 0#1).signExtend 13).signExtend 64 =
      start.place.code + BitVec.ofNat 64 target := by rw [pc, BitVec.add_assoc, lands]
  have straight : (before.cpu.advance 2).pc = start.place.code + BitVec.ofNat 64 (offset + 2) :=
    advancedPC (offset := offset) (width := 2) pc rfl
  have aligned := offsetEven entry even
  rw [← branch] at aligned
  have profile := before.profile entry
  have ran := Snappy.Uncompress.RISCV64.retireBNEZAt before.machine before.cpu before.registers _
    profile.misaValue (by decide +kernel) imm expanded aligned
  obtain ⟨after, retired, view, memory⟩ := registerRow entry before row pc ran rfl
  refine ⟨after, retired, ?_, memory⟩
  dsimp only
  rw [view, branch, straight]
  split <;> rfl

end Snappy.FrameUncompress.RISCV64

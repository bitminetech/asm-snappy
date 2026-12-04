import SnappyProofs.FrameCompress.RISCV64Transfers
import SnappyProofs.Uncompress.RISCV64Arithmetic
import SnappyProofs.RISCV64Control
import SnappyProofs.GetUncompressedLength.RISCV64Call

noncomputable section

namespace Snappy.FrameCompress.RISCV64

open LeanRV64D LeanRV64D.Functions SnappyProofs.RISCV64Scalar
open Snappy.Compress.RISCV64
open Snappy.Crc32c.RISCV64 (Site)
open Snappy.ReadLength.RISCV64 (Event afterJump afterJump_agrees afterJump_keeps run_JAL_zero
  afterWrite afterWrite_agrees afterWrite_mem afterWrite_system retireRTYPE retireITYPE retireAddImmediate)
open Snappy.GetUncompressedLength.RISCV64 (retireLinkedCall)

def reviewed (offset : Nat) : Site := (siteAt offset).getD reserveSite

theorem retireAddReg (m : RegisterMachine) (s : CPU) (regs : RegistersAgree m s) (dst x y : Reg) :
    RegisterRetires m 4 (.RTYPE (.Regidx y, .Regidx x, .Regidx dst, .ADD))
      ((s.put dst (s.reg x + s.reg y)).advance 4) :=
  ⟨_, retireRTYPE m s regs dst x y .ADD, afterWrite_agrees regs _ _ _, afterWrite_mem _ _ _ _ _,
    afterWrite_system _ _ _ _ _⟩

theorem retireOrImmediate (m : RegisterMachine) (s : CPU) (regs : RegistersAgree m s)
    (dst x : Reg) (imm : BitVec 12) :
    RegisterRetires m 4 (.ITYPE (imm, .Regidx x, .Regidx dst, .ORI))
      ((s.put dst (s.reg x ||| imm.signExtend 64)).advance 4) :=
  ⟨_, retireITYPE m s regs dst x imm .ORI, afterWrite_agrees regs _ _ _, afterWrite_mem _ _ _ _ _,
    afterWrite_system _ _ _ _ _⟩

theorem retireCompressedAddImmediate (m : RegisterMachine) (s : CPU) (regs : RegistersAgree m s)
    (dst : Reg) (imm : BitVec 6) :
    RegisterRetires m 2 (.C_ADDI (imm, .Regidx dst))
      ((s.put dst (s.reg dst + (imm.signExtend 12).signExtend 64)).advance 2) :=
  ⟨_, retireAddImmediate m s regs dst imm, afterWrite_agrees regs _ _ _, afterWrite_mem _ _ _ _ _,
    afterWrite_system _ _ _ _ _⟩

theorem retireUpper (m : RegisterMachine) (s : CPU) (regs : RegistersAgree m s)
    (dst : Reg) (imm : BitVec 6) :
    RegisterRetires m 2 (.C_LUI (imm, .Regidx dst))
      ((s.put dst (((imm.signExtend 20).append 0#12).signExtend 64)).advance 2) := by
  apply retire_expanded_register_write m s regs 2 _ (.UTYPE (imm.signExtend 20, .Regidx dst, .LUI))
  · rfl
  · change (execute_UTYPE (imm.signExtend 20) (.Regidx dst) .LUI).run _ = _
    simp only [execute_UTYPE, run_bind, run_pure, run_writeGpr, RETIRE_SUCCESS]
    rfl

theorem retireShiftRight (m : RegisterMachine) (s : CPU) (regs : RegistersAgree m s)
    (dst src : Reg) (imm : BitVec 6) :
    RegisterRetires m 4 (.SHIFTIOP (imm, .Regidx src, .Regidx dst, .SRLI))
      ((s.put dst (s.reg src >>> imm.toNat)).advance 4) := by
  apply retire_register_write m s regs 4 _ dst (s.reg src >>> imm.toNat)
  exact run_SHIFTIOP _ s (regs.next (s.advance 4).pc) dst src imm .SRLI


theorem branchAt {start : Invocation} {raw : Encoder.Image} (entry : Entry raw start) (cur : Cursor start)
    {site : Site} (located : siteAt site.1 = some site)
    (pc : cur.cpu.pc = start.place.code + BitVec.ofNat 64 site.1)
    (x y : Reg) (imm : BitVec 13) (op : bop)
    (encoding : site.2.1.bytes.length = 4 ∧ site.2.2 = .BTYPE (imm, .Regidx y, .Regidx x, op))
    (targetAligned : Sail.BitVec.access (cur.cpu.pc + imm.signExtend 64) 0 = 0#1) :
    ∃ after : Cursor start, Retires start.place.code (wrapperObserved cur.cpu site)
      cur.machine after.machine ∧
      after.cpu = {cur.cpu with pc := if branchTaken op (cur.cpu.reg x) (cur.cpu.reg y) then
        cur.cpu.pc + imm.signExtend 64 else (cur.cpu.advance 4).pc} ∧
      after.memory = cur.memory := by
  apply advanceRegister entry cur located pc
  rw [encoding.1, encoding.2]
  exact retire_BTYPE cur.machine cur.cpu cur.registers x y imm op _
    (cursorProfile entry cur).misaValue (by decide +kernel) targetAligned

theorem jumpRegisters {start : Invocation} {raw : Encoder.Image} (entry : Entry raw start)
    (cur : Cursor start) (compressed : BitVec 11) (imm : BitVec 21)
    (expansion : execute_C_J compressed = .ExecuteAs (.JAL (imm, .Regidx 0)))
    (aligned : Sail.BitVec.access (cur.cpu.pc + imm.signExtend 64) 0 = 0#1) :
    RegisterRetires cur.machine 2 (.C_J compressed)
      {cur.cpu with pc := cur.cpu.pc + imm.signExtend 64} := by
  let next := (cur.cpu.advance 2).pc
  let target := cur.cpu.pc + imm.signExtend 64
  let seed := setNextPC cur.machine next
  have profile := cursorProfile entry cur
  have feature := (SystemRegistersAgree.setNextPC cur.machine next .misa
    (by unfold IsSystemRegister; decide +kernel)).trans profile.misaValue
  have execute := run_JAL_zero seed cur.cpu (cur.registers.next next) imm next _
    (lookup_setNextPC cur.machine next) aligned feature (by decide +kernel)
  have expand : (executeSupported (.C_J compressed)).run seed =
      .ok (.ExecuteAs (.JAL (imm, .Regidx 0))) seed := by
    change EStateM.Result.ok (execute_C_J compressed) seed = _
    rw [expansion]
  have ran : (retireScalar 2 (.C_J compressed)).run cur.machine =
      .ok true (afterJump cur.machine cur.cpu target) :=
    run_retireScalar_expanded _ _ _ cur.registers 2 _ _ target expand execute (lookup_setNextPC seed target)
  have keeps := afterJump_keeps cur.machine cur.cpu target
  exact ⟨_, ran, afterJump_agrees cur.registers target, keeps.1, keeps.2⟩

theorem callRegisters {start : Invocation} {raw : Encoder.Image} (entry : Entry raw start)
    (cur : Cursor start) (imm : BitVec 21)
    (aligned : Sail.BitVec.access (cur.cpu.pc + imm.signExtend 64) 0 = 0#1) :
    RegisterRetires cur.machine 4 (.JAL (imm, .Regidx 1))
      {cur.cpu.put 1 (cur.cpu.advance 4).pc with pc := cur.cpu.pc + imm.signExtend 64} :=
  retireLinkedCall cur.machine cur.cpu cur.registers imm _ (cursorProfile entry cur).misaValue
    (by decide +kernel) aligned

end Snappy.FrameCompress.RISCV64

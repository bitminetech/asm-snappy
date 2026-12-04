import SnappyProofs.CompressBlock.RISCV64Transfers
import SnappyProofs.RISCV64Control
import SnappyProofs.ReadLength.RISCV64Transfer

noncomputable section

namespace Snappy.CompressBlock.RISCV64

open LeanRV64D LeanRV64D.Functions SnappyProofs.RISCV64Scalar
open Snappy.Crc32c.RISCV64 (Site)
open Snappy.ReadLength.RISCV64 (afterJump afterJump_agrees afterJump_keeps run_JAL_zero)
open Snappy.Compress.RISCV64.Encoder

theorem Cursor.branch {start : Call} (c : Cursor start) (entry : Entry image start) {site : Site}
    (found : siteAt site.offset = some site)
    (pc : c.cpu.pc = start.code + BitVec.ofNat 64 site.offset)
    (lhs rhs : Reg) (imm : BitVec 13) (op : bop)
    (encoded : site.encoding.bytes.length = 4 ∧
      site.instruction = .BTYPE (imm, .Regidx rhs, .Regidx lhs, op))
    (aligned : Sail.BitVec.access (c.cpu.pc + imm.signExtend 64) 0 = 0#1) :
    let target := if branchTaken op (c.cpu.reg lhs) (c.cpu.reg rhs) then c.cpu.pc + imm.signExtend 64
      else (c.cpu.advance 4).pc
    ∃ after : Cursor start, Retirement image start.code (observed c.cpu site) c.machine after.machine ∧
      after.cpu = {c.cpu with pc := target} ∧ after.memory = c.memory := by
  intro target
  apply c.regStep entry found pc (scope := scopeDataEmpty (by rw [encoded.2]; rfl))
  rw [encoded.1, encoded.2]
  exact retire_BTYPE c.machine c.cpu c.registers lhs rhs imm op _ (c.profile entry).misaValue
    (by decide +kernel) aligned

def jumpImmediate (imm : BitVec 11) : BitVec 21 := (imm ++ 0#1).signExtend 21

theorem retire_C_J_exact (m : RegisterMachine) (s : CPU) (regs : RegistersAgree m s)
    (imm : BitVec 11) (misa : m.regs.get? .misa = some 0x800000000014112d)
    (aligned : Sail.BitVec.access (s.pc + (jumpImmediate imm).signExtend 64) 0 = 0#1) :
    let target := s.pc + (jumpImmediate imm).signExtend 64
    RegisterRetires m 2 (.C_J imm) {s with pc := target} := by
  let next := s.pc + BitVec.ofNat 64 2
  let target := s.pc + (jumpImmediate imm).signExtend 64
  let seed := setNextPC m next
  have feature := SystemRegistersAgree.setNextPC m next .misa (by unfold IsSystemRegister; decide +kernel)
  have action := run_JAL_zero seed s (regs.next next) (jumpImmediate imm) next 0x800000000014112d
    (lookup_setNextPC m next) aligned (feature.trans misa) (by decide +kernel)
  have expanded : (executeSupported (.C_J imm)).run seed =
      .ok (.ExecuteAs (.JAL (jumpImmediate imm, .Regidx 0))) seed := rfl
  have ran := run_retireScalar_expanded m (setNextPC seed target) s regs 2 _ _ target
    expanded action (lookup_setNextPC seed target)
  refine ⟨afterJump m s target, ran, afterJump_agrees regs target, ?_, ?_⟩
  · exact (afterJump_keeps m s target).1
  · exact (afterJump_keeps m s target).2

theorem Cursor.jump {start : Call} (c : Cursor start) (entry : Entry image start) {site : Site}
    (found : siteAt site.offset = some site)
    (pc : c.cpu.pc = start.code + BitVec.ofNat 64 site.offset) (imm : BitVec 11)
    (encoded : site.encoding.bytes.length = 2 ∧ site.instruction = .C_J imm)
    (aligned : Sail.BitVec.access (c.cpu.pc + (jumpImmediate imm).signExtend 64) 0 = 0#1) :
    ∃ after : Cursor start, Retirement image start.code (observed c.cpu site) c.machine after.machine ∧
      after.cpu = {c.cpu with pc := c.cpu.pc + (jumpImmediate imm).signExtend 64} ∧ after.memory = c.memory := by
  apply c.regStep entry found pc (scope := scopeDataEmpty (by rw [encoded.2]; rfl))
  rw [encoded.1, encoded.2]
  exact retire_C_J_exact c.machine c.cpu c.registers imm (c.profile entry).misaValue aligned

theorem retire_C_ADDI_exact (m : RegisterMachine) (s : CPU) (regs : RegistersAgree m s)
    (dst : Reg) (imm : BitVec 6) :
    RegisterRetires m 2 (.C_ADDI (imm, .Regidx dst))
      ((s.put dst (s.reg dst + (imm.signExtend 12).signExtend 64)).advance 2) := by
  apply retire_expanded_register_write m s regs 2 _ (.ITYPE (imm.signExtend 12, .Regidx dst, .Regidx dst, .ADDI))
  · rfl
  · exact run_ITYPE _ s (regs.next (s.advance 2).pc) dst dst (imm.signExtend 12) .ADDI

theorem retire_C_SLLI_exact (m : RegisterMachine) (s : CPU) (regs : RegistersAgree m s)
    (dst : Reg) (count : BitVec 6) :
    RegisterRetires m 2 (.C_SLLI (count, .Regidx dst))
      ((s.put dst (s.reg dst <<< count.toNat)).advance 2) := by
  apply retire_expanded_register_write m s regs 2 _ (.SHIFTIOP (count, .Regidx dst, .Regidx dst, .SLLI))
  · rfl
  · exact run_SHIFTIOP _ s (regs.next (s.advance 2).pc) dst dst count .SLLI

end Snappy.CompressBlock.RISCV64

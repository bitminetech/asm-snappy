import SnappyProofs.FrameCompress.RISCV64Registers

noncomputable section

namespace Snappy.FrameCompress.RISCV64
open LeanRV64D LeanRV64D.Functions SnappyProofs.RISCV64Scalar
open Snappy.Compress.RISCV64
open Snappy.Crc32c.RISCV64 (Site)
open Snappy.ReadLength.RISCV64 (Event retireRTYPE retireITYPE afterWrite_agrees afterWrite_mem afterWrite_system)
open Snappy.GetUncompressedLength.RISCV64 (retireMove retireAdd retireStackArgument stackArgImmediate)

inductive Operation where
  | add (dst x y : Reg)
  | sub (dst x y : Reg)
  | addImm (dst src : Reg) (imm : BitVec 12)
  | orImm (dst src : Reg) (imm : BitVec 12)
  | upper (dst : Reg) (imm : BitVec 20)
  | srli (dst src : Reg) (imm : BitVec 6)
  | cAdd (dst src : Reg)
  | cAddImm (dst : Reg) (imm : BitVec 6)
  | cUpper (dst : Reg) (imm : BitVec 6)
  | cLi (dst : Reg) (imm : BitVec 6)
  | cMv (dst src : Reg)
  | cSlli (dst : Reg) (imm : BitVec 6)
  | cStackAddress (dst : BitVec 3) (imm : BitVec 8)

def Operation.width : Operation → Nat
  | .add .. | .sub .. | .addImm .. | .orImm .. | .upper .. | .srli .. => 4
  | _ => 2

def Operation.instruction : Operation → instruction
  | .add d a b => .RTYPE (.Regidx b, .Regidx a, .Regidx d, .ADD)
  | .sub d a b => .RTYPE (.Regidx b, .Regidx a, .Regidx d, .SUB)
  | .addImm d s i => .ITYPE (i, .Regidx s, .Regidx d, .ADDI)
  | .orImm d s i => .ITYPE (i, .Regidx s, .Regidx d, .ORI)
  | .upper d i => .UTYPE (i, .Regidx d, .LUI)
  | .srli d s i => .SHIFTIOP (i, .Regidx s, .Regidx d, .SRLI)
  | .cAdd d s => .C_ADD (.Regidx d, .Regidx s)
  | .cAddImm d i => .C_ADDI (i, .Regidx d)
  | .cUpper d i => .C_LUI (i, .Regidx d)
  | .cLi d i => .C_LI (i, .Regidx d)
  | .cMv d s => .C_MV (.Regidx d, .Regidx s)
  | .cSlli d i => .C_SLLI (i, .Regidx d)
  | .cStackAddress d i => .C_ADDI4SPN (.Cregidx d, i)

def Operation.destination : Operation → Reg
  | .add d .. | .sub d .. | .addImm d .. | .orImm d .. | .upper d ..
  | .srli d .. | .cAdd d .. | .cAddImm d .. | .cUpper d .. | .cLi d ..
  | .cMv d .. | .cSlli d .. => d
  | .cStackAddress d _ => 1#2 ++ d

def Operation.value (s : CPU) : Operation → Addr
  | .add _ a b => s.reg a + s.reg b
  | .sub _ a b => s.reg a - s.reg b
  | .addImm _ a i => s.reg a + i.signExtend 64
  | .orImm _ a i => s.reg a ||| i.signExtend 64
  | .upper _ i => (i ++ 0#12).signExtend 64
  | .srli _ a i => s.reg a >>> i.toNat
  | .cAdd d a => s.reg d + s.reg a
  | .cAddImm d i => s.reg d + (i.signExtend 12).signExtend 64
  | .cUpper _ i => ((i.signExtend 20).append 0#12).signExtend 64
  | .cLi _ i => (i.signExtend 12).signExtend 64
  | .cMv _ a => s.reg a
  | .cSlli d i => s.reg d <<< i.toNat
  | .cStackAddress _ i => s.reg 2 + (stackArgImmediate i).signExtend 64

def Operation.apply (s : CPU) (op : Operation) : CPU :=
  (s.put op.destination (op.value s)).advance op.width

theorem Operation.retire (op : Operation) (m : RegisterMachine) (s : CPU) (regs : RegistersAgree m s) :
    RegisterRetires m op.width op.instruction (op.apply s) := by
  cases op with
  | add d a b => exact retireAddReg m s regs d a b
  | sub d a b =>
    change RegisterRetires m 4 (.RTYPE (.Regidx b, .Regidx a, .Regidx d, .SUB))
      ((s.put d (s.reg a - s.reg b)).advance 4)
    exact ⟨_, retireRTYPE m s regs d a b .SUB, afterWrite_agrees regs _ _ _, afterWrite_mem _ _ _ _ _,
      afterWrite_system _ _ _ _ _⟩
  | addImm d a i =>
    change RegisterRetires m 4 (.ITYPE (i, .Regidx a, .Regidx d, .ADDI))
      ((s.put d (s.reg a + i.signExtend 64)).advance 4)
    exact ⟨_, retireITYPE m s regs d a i .ADDI, afterWrite_agrees regs _ _ _, afterWrite_mem _ _ _ _ _,
      afterWrite_system _ _ _ _ _⟩
  | orImm d a i => exact retireOrImmediate m s regs d a i
  | upper d i =>
    change RegisterRetires m 4 (.UTYPE (i, .Regidx d, .LUI))
      ((s.put d ((i ++ 0#12).signExtend 64)).advance 4)
    apply retire_register_write m s regs
    change (execute_UTYPE i (.Regidx d) .LUI).run _ = _
    simp only [execute_UTYPE, run_bind, run_pure, run_writeGpr, RETIRE_SUCCESS]
    rfl
  | srli d a i => exact retireShiftRight m s regs d a i
  | cAdd d a => exact retireAdd m s regs d a
  | cAddImm d i => exact retireCompressedAddImmediate m s regs d i
  | cUpper d i => exact retireUpper m s regs d i
  | cLi d i => exact retire_C_LI m s regs d i
  | cMv d a => exact retireMove m s regs d a
  | cSlli d i =>
    change RegisterRetires m 2 (.C_SLLI (i, .Regidx d))
      ((s.put d (s.reg d <<< i.toNat)).advance 2)
    apply retire_expanded_register_write m s regs 2 _ (.SHIFTIOP (i, .Regidx d, .Regidx d, .SLLI))
    · rfl
    · exact run_SHIFTIOP _ s (regs.next (s.advance 2).pc) d d i .SLLI
  | cStackAddress d i => exact retireStackArgument m s regs d (1#2 ++ d) i rfl

theorem Operation.noData (s : CPU) (op : Operation) : Encoder.data s op.instruction = [] := by
  cases op <;> rfl

inductive Linear : Nat → List Operation → Prop where
  | stop (offset : Nat) : Linear offset []
  | step {offset : Nat} {op : Operation} {rest : List Operation} (site : Site)
      (found : siteAt offset = some site) (address : site.offset = offset)
      (width : site.encoding.bytes.length = op.width) (shape : site.instruction = op.instruction)
      (tail : Linear (offset + op.width) rest) : Linear offset (op :: rest)

def sequence (s : CPU) (ops : List Operation) : CPU := ops.foldl Operation.apply s

def linearTrace (base : Addr) (offset : Nat) : List Operation → List Event
  | [] => []
  | op :: rest => Snappy.ReadLength.RISCV64.site base offset op.width :: linearTrace base (offset + op.width) rest

theorem Linear.replay {start : Invocation} {raw : Encoder.Image} (entry : Entry raw start)
    {offset : Nat} {ops : List Operation} (program : Linear offset ops)
    (before : Cursor start) (pc : before.cpu.pc = start.place.code + BitVec.ofNat 64 offset) :
    ∃ finish : Cursor start, Path start.place.code (linearTrace start.place.code offset ops) before.machine finish.machine ∧
      finish.cpu = sequence before.cpu ops ∧ finish.memory = before.memory := by
  induction program generalizing before with
  | stop => exact ⟨before, .done _, rfl, rfl⟩
  | @step offset op rest site found address width shape _ ih =>
    have loc : siteAt site.1 = some site := by
      have address' : site.1 = offset := address
      rw [address']
      exact found
    obtain ⟨after, step, view, same⟩ := registerAt entry before loc address pc width shape
      (op.noData before.cpu) (op.retire before.machine before.cpu before.registers)
    have advanced : after.cpu.pc = start.place.code + BitVec.ofNat 64 (offset + op.width) := by
      rw [view, Operation.apply, CPU.advance, CPU.put, pc, BitVec.add_assoc, BitVec.ofNat_add_ofNat]
    obtain ⟨finish, tail, result, preserved⟩ := ih after advanced
    refine ⟨finish, .step step tail, ?_, preserved.trans same⟩
    rw [result, view]
    rfl

end Snappy.FrameCompress.RISCV64

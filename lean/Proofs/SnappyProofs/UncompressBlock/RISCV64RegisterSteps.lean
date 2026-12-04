import SnappyProofs.UncompressBlock.RISCV64Steps

noncomputable section

namespace Snappy.UncompressBlock.RISCV64

open LeanRV64D LeanRV64D.Functions SnappyProofs.RISCV64Scalar
open Snappy.ReadLength.RISCV64 (afterWrite afterWriteView afterWrite_agrees afterWrite_system afterWrite_mem
  retireAddImmediate retireLoadImmediate retireRTYPE retireITYPE)

def writeView (current : View) (width : Nat) (dest : Reg) (value : Addr) : View :=
  ⟨afterWrite current.machine current.registers width dest value,
   afterWriteView current.registers width dest value, current.memory⟩

theorem writeView_dest (current : View) (width : Nat) (dest : Reg) (value : Addr)
    (notZero : dest ≠ (0 : Reg)) : (writeView current width dest value).registers.reg dest = value := by
  change (current.registers.put dest value).reg dest = value
  rw [reg_put, ite_eq_right notZero, ite_eq_left rfl]

theorem writeView_other (current : View) (width : Nat) (dest : Reg) (value : Addr) (r : Reg)
    (distinct : r ≠ dest) : (writeView current width dest value).registers.reg r = current.registers.reg r := by
  change (current.registers.put dest value).reg r = current.registers.reg r
  rw [reg_put]
  by_cases zero : r = (0 : Reg)
  · subst r
    rfl
  · rw [ite_eq_right zero, ite_eq_right distinct]

theorem writeView_pc (current : View) (width : Nat) (dest : Reg) (value : Addr) :
    (writeView current width dest value).registers.pc = current.registers.pc + BitVec.ofNat 64 width := rfl

private theorem replay_written {call : Invocation} {current : View} {offset width : Nat}
    {ins : instruction} {dest : Reg} {value : Addr}
    (encoding : AtEncoding offset width ins) (entry : Entry call) (live : Live call current)
    (pc : current.registers.pc = call.place.code + BitVec.ofNat 64 offset)
    (noData : dataOperations current.registers.reg ins = [])
    (retire : (retireScalar width ins).run current.machine =
      .ok true (afterWrite current.machine current.registers width dest value)) :
    ScopedPath call.place [observed current.registers (exactSite offset)] current.machine
      (writeView current width dest value).machine ∧ Live call (writeView current width dest value) := by
  exact ⟨ScopedPath.noData entry (encoding.retired entry live pc retire) (by rw [encoding.exact, noData])
      (afterWrite_silent _ _ _ _ _),
    live.readOnly (afterWrite_agrees live.registers _ _ _)
      (afterWrite_system _ _ _ _ _) (afterWrite_mem _ _ _ _ _)⟩

theorem replay_addi_compressed {call : Invocation} {current : View} {offset : Nat} (dest : Reg) (imm : BitVec 6)
    (encoding : AtEncoding offset 2 (.C_ADDI (imm, .Regidx dest))) (entry : Entry call) (live : Live call current)
    (pc : current.registers.pc = call.place.code + BitVec.ofNat 64 offset) :
    let next := writeView current 2 dest (current.registers.reg dest + (imm.signExtend 12).signExtend 64)
    ScopedPath call.place [observed current.registers (exactSite offset)] current.machine next.machine ∧
      Live call next :=
  replay_written encoding entry live pc rfl (retireAddImmediate current.machine current.registers live.registers dest imm)

theorem replay_li_compressed {call : Invocation} {current : View} {offset : Nat} (dest : Reg) (imm : BitVec 6)
    (encoding : AtEncoding offset 2 (.C_LI (imm, .Regidx dest))) (entry : Entry call) (live : Live call current)
    (pc : current.registers.pc = call.place.code + BitVec.ofNat 64 offset) :
    let next := writeView current 2 dest ((imm.signExtend 12).signExtend 64)
    ScopedPath call.place [observed current.registers (exactSite offset)] current.machine next.machine ∧
      Live call next :=
  replay_written encoding entry live pc rfl (retireLoadImmediate current.machine current.registers live.registers dest imm)

theorem replay_binary {call : Invocation} {current : View} {offset : Nat} (dest first second : Reg) (operation : rop)
    (encoding : AtEncoding offset 4 (.RTYPE (.Regidx second, .Regidx first, .Regidx dest, operation)))
    (entry : Entry call) (live : Live call current)
    (pc : current.registers.pc = call.place.code + BitVec.ofNat 64 offset) :
    let a := current.registers.reg first
    let b := current.registers.reg second
    let value : Addr := match operation with
      | .ADD => a + b
      | .SUB => a - b
      | .AND => a &&& b
      | .OR => a ||| b
      | .XOR => a ^^^ b
      | .SLT => if a.toInt < b.toInt then 1 else 0
      | .SLTU => if a.toNat < b.toNat then 1 else 0
      | .SLL => a <<< (b.setWidth 6).toNat
      | .SRL => a >>> (b.setWidth 6).toNat
      | .SRA => a.sshiftRight (b.setWidth 6).toNat
    let next := writeView current 4 dest value
    ScopedPath call.place [observed current.registers (exactSite offset)] current.machine next.machine ∧
      Live call next := by
  cases operation <;> exact replay_written encoding entry live pc rfl
    (retireRTYPE current.machine current.registers live.registers dest first second _)

theorem replay_immediate {call : Invocation} {current : View} {offset : Nat}
    (dest source : Reg) (imm : BitVec 12) (operation : iop)
    (encoding : AtEncoding offset 4 (.ITYPE (imm, .Regidx source, .Regidx dest, operation)))
    (entry : Entry call) (live : Live call current)
    (pc : current.registers.pc = call.place.code + BitVec.ofNat 64 offset) :
    let a := current.registers.reg source
    let b := imm.signExtend 64
    let value : Addr := match operation with
      | .ADDI => a + b
      | .ANDI => a &&& b
      | .ORI => a ||| b
      | .XORI => a ^^^ b
      | .SLTI => if a.toInt < b.toInt then 1 else 0
      | .SLTIU => if a.toNat < b.toNat then 1 else 0
    let next := writeView current 4 dest value
    ScopedPath call.place [observed current.registers (exactSite offset)] current.machine next.machine ∧
      Live call next := by
  cases operation <;> exact replay_written encoding entry live pc rfl
    (retireITYPE current.machine current.registers live.registers dest source imm _)

theorem replay_add_compressed {call : Invocation} {current : View} {offset : Nat} (dest source : Reg)
    (encoding : AtEncoding offset 2 (.C_ADD (.Regidx dest, .Regidx source)))
    (entry : Entry call) (live : Live call current)
    (pc : current.registers.pc = call.place.code + BitVec.ofNat 64 offset) :
    let value := current.registers.reg dest + current.registers.reg source
    let next := writeView current 2 dest value
    ScopedPath call.place [observed current.registers (exactSite offset)] current.machine next.machine ∧
      Live call next := by
  apply replay_written encoding entry live pc rfl
  apply run_retireScalar_expanded _ _ _ live.registers 2 _ (.RTYPE (.Regidx source, .Regidx dest, .Regidx dest, .ADD))
  · rfl
  · exact run_RTYPE _ _ (live.registers.next _) dest dest source .ADD
  · rw [lookup_writeGpr_nextPC]
    simp [setNextPC]

theorem replay_move_compressed {call : Invocation} {current : View} {offset : Nat} (dest source : Reg)
    (encoding : AtEncoding offset 2 (.C_MV (.Regidx dest, .Regidx source)))
    (entry : Entry call) (live : Live call current)
    (pc : current.registers.pc = call.place.code + BitVec.ofNat 64 offset) :
    let next := writeView current 2 dest (current.registers.reg source)
    ScopedPath call.place [observed current.registers (exactSite offset)] current.machine next.machine ∧
      Live call next := by
  apply replay_written encoding entry live pc rfl
  apply run_retireScalar_expanded _ _ _ live.registers 2 _ (.RTYPE (.Regidx source, .Regidx 0, .Regidx dest, .ADD))
  · rfl
  · have executed := run_RTYPE _ _ (live.registers.next (current.registers.pc + BitVec.ofNat 64 2)) dest 0 source .ADD
    have zero : current.registers.reg 0 = 0#64 := rfl
    change (execute_RTYPE (.Regidx source) (.Regidx 0) (.Regidx dest) .ADD).run
      (setNextPC current.machine (current.registers.pc + BitVec.ofNat 64 2)) = _
    simpa only [zero, BitVec.zero_add] using executed
  · rw [lookup_writeGpr_nextPC]
    simp [setNextPC]

theorem replay_srli {call : Invocation} {current : View} {offset : Nat} (dest source : Reg) (imm : BitVec 6)
    (encoding : AtEncoding offset 4 (.SHIFTIOP (imm, .Regidx source, .Regidx dest, .SRLI)))
    (entry : Entry call) (live : Live call current)
    (pc : current.registers.pc = call.place.code + BitVec.ofNat 64 offset) :
    let next := writeView current 4 dest (current.registers.reg source >>> imm.toNat)
    ScopedPath call.place [observed current.registers (exactSite offset)] current.machine next.machine ∧
      Live call next := by
  apply replay_written encoding entry live pc rfl
  apply run_retireScalar _ _ _ live.registers
  · exact run_SHIFTIOP _ _ (live.registers.next _) dest source imm .SRLI
  · rw [lookup_writeGpr_nextPC]
    simp [setNextPC]

theorem replay_slli_compressed {call : Invocation} {current : View} {offset : Nat} (dest : Reg) (imm : BitVec 6)
    (encoding : AtEncoding offset 2 (.C_SLLI (imm, .Regidx dest)))
    (entry : Entry call) (live : Live call current)
    (pc : current.registers.pc = call.place.code + BitVec.ofNat 64 offset) :
    let next := writeView current 2 dest (current.registers.reg dest <<< imm.toNat)
    ScopedPath call.place [observed current.registers (exactSite offset)] current.machine next.machine ∧
      Live call next := by
  apply replay_written encoding entry live pc rfl
  apply run_retireScalar_expanded _ _ _ live.registers 2 _ (.SHIFTIOP (imm, .Regidx dest, .Regidx dest, .SLLI))
  · rfl
  · exact run_SHIFTIOP _ _ (live.registers.next _) dest dest imm .SLLI
  · rw [lookup_writeGpr_nextPC]
    simp [setNextPC]

end Snappy.UncompressBlock.RISCV64

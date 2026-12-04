import SnappyProofs.ReadLength.RISCV64Compressed

noncomputable section

namespace Snappy.ReadLength.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 SnappyProofs.RISCV64Scalar

def afterWrite (m : RegisterMachine) (s : CPU) (bytes : Nat) (dst : Reg) (value : Addr) :
    RegisterMachine :=
  let next := s.pc + BitVec.ofNat 64 bytes
  setPC (writeGpr (setNextPC m next) dst value) next

def afterWriteView (s : CPU) (bytes : Nat) (dst : Reg) (value : Addr) : CPU :=
  { s.put dst value with pc := s.pc + BitVec.ofNat 64 bytes }

theorem afterWrite_agrees {m : RegisterMachine} {s : CPU} (h : RegistersAgree m s)
    (bytes : Nat) (dst : Reg) (value : Addr) :
    RegistersAgree (afterWrite m s bytes dst value) (afterWriteView s bytes dst value) :=
  (((h.next _).put dst value).setPC _)

theorem afterWrite_mem (m : RegisterMachine) (s : CPU) (bytes : Nat) (d : Reg) (value : Addr) :
    (afterWrite m s bytes d value).mem = m.mem := by
  simp [afterWrite]

theorem afterWrite_system (m : RegisterMachine) (s : CPU) (bytes : Nat) (d : Reg) (value : Addr) :
    SystemRegistersAgree m (afterWrite m s bytes d value) := by
  let next := s.pc + BitVec.ofNat 64 bytes
  exact (SystemRegistersAgree.setNextPC m next).trans
    ((SystemRegistersAgree.writeGpr (setNextPC m next) d value).trans
      (SystemRegistersAgree.setPC (writeGpr (setNextPC m next) d value) next))

private theorem writtenNext (m : RegisterMachine) (dst : Reg) (value next : Addr) :
    (writeGpr (setNextPC m next) dst value).regs.get? .nextPC = some next := by
  rw [lookup_writeGpr_nextPC]
  simp [setNextPC]

theorem retireRTYPE (m : RegisterMachine) (s : CPU) (h : RegistersAgree m s)
    (d x y : Reg) (op : rop) :
    let a := s.reg x
    let b := s.reg y
    let v : Addr :=
      match op with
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
    (retireScalar 4 (.RTYPE (.Regidx y, .Regidx x, .Regidx d, op))).run m =
      .ok true (afterWrite m s 4 d v) := by
  dsimp only
  apply run_retireScalar m _ s h
  · exact run_RTYPE _ s (h.next _) d x y op
  · apply writtenNext

theorem retireITYPE (m : RegisterMachine) (s : CPU) (h : RegistersAgree m s)
    (d x : Reg) (imm : BitVec 12) (op : iop) :
    let a := s.reg x
    let b := imm.signExtend 64
    let v : Addr :=
      match op with
      | .ADDI => a + b
      | .ANDI => a &&& b
      | .ORI => a ||| b
      | .XORI => a ^^^ b
      | .SLTI => if a.toInt < b.toInt then 1 else 0
      | .SLTIU => if a.toNat < b.toNat then 1 else 0
    (retireScalar 4 (.ITYPE (imm, .Regidx x, .Regidx d, op))).run m =
      .ok true (afterWrite m s 4 d v) := by
  dsimp only
  apply run_retireScalar m _ s h
  · exact run_ITYPE _ s (h.next _) d x imm op
  · apply writtenNext

theorem retireLoadImmediate (m : RegisterMachine) (s : CPU) (h : RegistersAgree m s)
    (d : Reg) (imm : BitVec 6) :
    (retireScalar 2 (.C_LI (imm, .Regidx d))).run m =
      .ok true (afterWrite m s 2 d ((imm.signExtend 12).signExtend 64)) := by
  apply run_retireScalar_expanded m _ s h 2 _ (.ITYPE (imm.signExtend 12, .Regidx 0, .Regidx d, .ADDI))
  · rfl
  · change (execute_ITYPE (imm.signExtend 12) (.Regidx 0) (.Regidx d) .ADDI).run _ = _
    have zero : (0 : Addr) = 0#64 := by decide +kernel
    simpa only [reg_zero, zero, BitVec.zero_add] using
      run_ITYPE _ s (h.next (s.pc + BitVec.ofNat 64 2)) d 0 (imm.signExtend 12) .ADDI
  · apply writtenNext

theorem retireAddImmediate (m : RegisterMachine) (s : CPU) (h : RegistersAgree m s)
    (d : Reg) (imm : BitVec 6) :
    (retireScalar 2 (.C_ADDI (imm, .Regidx d))).run m =
      .ok true (afterWrite m s 2 d (s.reg d + (imm.signExtend 12).signExtend 64)) := by
  apply run_retireScalar_expanded m _ s h 2 _ (.ITYPE (imm.signExtend 12, .Regidx d, .Regidx d, .ADDI))
  · rfl
  · exact run_ITYPE _ s (h.next _) d d (imm.signExtend 12) .ADDI
  · apply writtenNext

def afterBranch (m : RegisterMachine) (s : CPU) (taken : Bool) (delta : Addr) : RegisterMachine :=
  let fallthrough := s.pc + 4#64
  let initial := setNextPC m fallthrough
  if taken then setPC (setNextPC initial (s.pc + delta)) (s.pc + delta)
  else setPC initial fallthrough

def afterBranchView (s : CPU) (taken : Bool) (delta : Addr) : CPU :=
  { s with pc := if taken then s.pc + delta else s.pc + 4#64 }

theorem afterBranch_agrees {m : RegisterMachine} {s : CPU} (h : RegistersAgree m s)
    (taken : Bool) (delta : Addr) :
    RegistersAgree (afterBranch m s taken delta) (afterBranchView s taken delta) := by
  cases taken
  · exact (h.next _).setPC _
  · exact ((h.next _).next _).setPC _

theorem afterBranch_system (m : RegisterMachine) (s : CPU) (taken : Bool) (delta : Addr) :
    SystemRegistersAgree m (afterBranch m s taken delta) := by
  cases taken
  · exact (SystemRegistersAgree.setNextPC m _).trans (SystemRegistersAgree.setPC _ _)
  · exact (SystemRegistersAgree.setNextPC m _).trans
      ((SystemRegistersAgree.setNextPC _ _).trans (SystemRegistersAgree.setPC _ _))

theorem afterBranch_mem (m : RegisterMachine) (s : CPU) (taken : Bool) (delta : Addr) :
    (afterBranch m s taken delta).mem = m.mem := by
  cases taken <;> rfl

theorem retireBranch (m : RegisterMachine) (s : CPU) (h : RegistersAgree m s)
    (x y : Reg) (imm : BitVec 13) (op : bop) (misaValue : Addr)
    (aligned : Sail.BitVec.access (s.pc + imm.signExtend 64) 0 = 0#1)
    (enabled : (setNextPC m (s.pc + 4#64)).regs.get? .misa = some misaValue)
    (zca : _get_Misa_C misaValue = 1#1) :
    (retireScalar 4 (.BTYPE (imm, .Regidx y, .Regidx x, op))).run m =
      .ok true (afterBranch m s (branchTaken op (s.reg x) (s.reg y)) (imm.signExtend 64)) := by
  let t := setNextPC m (s.pc + 4#64)
  have eqWidth : (4#64 : Addr) = BitVec.ofNat 64 4 := by decide +kernel
  have run := run_BTYPE t s (h.next _) x y imm op misaValue aligned enabled zca
  by_cases taken : branchTaken op (s.reg x) (s.reg y) = true
  · rw [ite_eq_left taken] at run
    simp only [afterBranch, ite_eq_left taken]
    have exec : (executeSupported (.BTYPE (imm, .Regidx y, .Regidx x, op))).run
        (setNextPC m (s.pc + BitVec.ofNat 64 4)) =
        .ok (.Retire_Success ()) (setNextPC t (s.pc + imm.signExtend 64)) := by
      rw [← eqWidth]
      exact run
    exact run_retireScalar _ _ _ h _ _ _ exec (by simp [setNextPC])
  · rw [ite_eq_right taken] at run
    simp only [afterBranch, ite_eq_right taken]
    have exec : (executeSupported (.BTYPE (imm, .Regidx y, .Regidx x, op))).run
        (setNextPC m (s.pc + BitVec.ofNat 64 4)) = .ok (.Retire_Success ()) t := by
      rw [← eqWidth]
      exact run
    exact run_retireScalar _ _ _ h _ _ _ exec (by simp [setNextPC])

end Snappy.ReadLength.RISCV64

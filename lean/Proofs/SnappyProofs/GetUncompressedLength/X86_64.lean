import X86.Semantics

namespace Snappy.GetUncompressedLength.X86_64

open X86

private def operand (base : GPR) (offset : Val) : Operand := .mem { base := some base, disp := offset }

private def testStatus : Instr := ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩
private def skipStore : Instr := ⟨.jcc .ne 8, 2⟩
private def loadLength : Instr := ⟨.mov .q (.reg .rcx) (operand .rsp 16), 5⟩
private def storeLength : Instr := ⟨.mov .q (operand .rbx 0) (.reg .rcx), 3⟩
private def freeFrame : Instr := ⟨.bin .add .q (.reg .rsp) (.imm 32), 4⟩
private def restoreRBX : Instr := ⟨.pop .q (.reg .rbx), 1⟩
private def returnCaller : Instr := ⟨.ret, 1⟩

private theorem testStatus_effect (s : Cpu) (live : s.ms = none) :
    step testStatus s = ((s.undefBit.2).setFlags
      (Flags.logic .q s.regs.rax s.undefBit.1 s.flags)).setRip (s.rip + 3#64) := by
  simp [testStatus, step, Cpu.stopped, live, wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.getReg, Cpu.undefBit, Regs.get]

/-- Execute the decoded post-call instructions. A refusal branches around
both output-related instructions. The model still checks the jump target. -/
def afterReadLength (s : Cpu) : Cpu :=
  let branched := step skipStore (step testStatus s)
  let next := if branched.rip = s.rip + 5#64 then
    step storeLength (step loadLength branched)
  else branched
  step returnCaller (step restoreRBX (step freeFrame next))

private theorem branch_effect (s : Cpu) (live : s.ms = none)
    (branchTarget : canonical (s.rip + 13#64) = true) :
    step skipStore (step testStatus s) =
      ((s.undefBit.2).setFlags (Flags.logic .q s.regs.rax s.undefBit.1 s.flags)).setRip
        (if s.regs.rax = 0#64 then s.rip + 5#64 else s.rip + 13#64) := by
  change canonical (s.rip + 13#64) = true at branchTarget
  rw [testStatus_effect _ live]
  simp [skipStore, step, Cpu.stopped, live, Cpu.undefBit, Cpu.setFlags, Cpu.setRip,
    Cc.eval, Flags.logic, Flags.fromResult, Value.isZero, Cpu.setRipChecked,
    BitVec.add_assoc, branchTarget]
  split <;> rfl

private theorem loadLength_effect (s : Cpu) (live : s.ms = none) :
    step loadLength s =
      (s.setReg .q .rcx (s.mem.readSize .q (s.regs.rsp + 16#64))).setRip (s.rip + 5#64) := by
  simp [loadLength, step, Cpu.stopped, live, wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.writeOperand, Cpu.readMem,
    operand, Ea.addr, Ea.offset, Regs.get]

private theorem storeLength_effect (s : Cpu) (live : s.ms = none) :
    step storeLength s =
      (s.writeMem .q s.regs.rbx s.regs.rcx).setRip (s.rip + 3#64) := by
  simp [storeLength, step, Cpu.stopped, live, wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.writeOperand, Cpu.getReg,
    operand, Ea.addr, Ea.offset, Regs.get]

private theorem freeFrame_effect (s : Cpu) (live : s.ms = none) :
    step freeFrame s =
      ((s.setFlags (Flags.add .q s.regs.rsp 32 s.flags)).setReg .q .rsp
        (s.regs.rsp + 32#64)).setRip (s.rip + 4#64) := by
  simp [freeFrame, step, Cpu.stopped, live, wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.writeOperand,
    Cpu.getReg, Flags.addResult, Regs.get]

private theorem restoreRBX_effect (s : Cpu) (live : s.ms = none) :
    step restoreRBX s =
      ((s.setReg .q .rsp (s.regs.rsp + 8#64)).setReg .q .rbx
        (s.mem.readSize .q s.regs.rsp)).setRip (s.rip + 1#64) := by
  simp [restoreRBX, step, Cpu.stopped, live, Cpu.popValue, Cpu.readMem, Cpu.writeOperand,
    Regs.get, Size.bytes]

private theorem returnCaller_effect (s : Cpu) (live : s.ms = none)
    (address : canonical (s.mem.readSize .q s.regs.rsp) = true) :
    step returnCaller s =
      (s.setReg .q .rsp (s.regs.rsp + 8#64)).setRip (s.mem.readSize .q s.regs.rsp) := by
  simp [returnCaller, step, Cpu.stopped, live, Cpu.readMem, Regs.get, address, Cpu.setRip]


/-- Bytewise disjointness of two eight-byte words in the flat address space. -/
def WordDisjoint (left right : Val) : Prop :=
  ∀ i < 8, ∀ j < 8, left + BitVec.ofNat 64 i ≠ right + BitVec.ofNat 64 j

private theorem readByte_after_other_store (m : Mem) (base value address : Val) (count : Nat)
    (apart : ∀ i < count, address ≠ base + BitVec.ofNat 64 i) :
    (m.writeN base value count).read address = m.read address := by
  induction count generalizing m base value with
  | zero => rfl
  | succ count ih =>
    rw [Mem.writeN, ih]
    · apply Mem.read_write_ne
      simpa using apart 0 (by omega)
    · intro i bound
      change address ≠ base + 1#64 + BitVec.ofNat 64 i
      simpa only [BitVec.ofNat_add, BitVec.add_assoc, BitVec.add_comm 1#64] using
        apart (i + 1) (by omega)

private theorem readWord_after_other_store (m : Mem) (src dst value : Val)
    (apart : WordDisjoint src dst) :
    (m.writeSize .q dst value).readSize .q src = m.readSize .q src := by
  apply Mem.readN_congr
  intro i within
  exact readByte_after_other_store m dst value _ 8 (apart i within)

private def tested (s : Cpu) : Cpu :=
  s.undefBit.2.setFlags (Flags.logic .q s.regs.rax s.undefBit.1 s.flags)

private theorem epilogue (s : Cpu) (live : s.ms = none)
    (returnTarget : canonical (s.mem.readSize .q (s.regs.rsp + 40#64)) = true) :
    let out := step returnCaller (step restoreRBX (step freeFrame s))
    out.rip = s.mem.readSize .q (s.regs.rsp + 40#64) ∧ out.ms = none ∧
      out.regs = { s.regs with
        rsp := s.regs.rsp + 48#64, rbx := s.mem.readSize .q (s.regs.rsp + 32#64) } ∧
      out.mem = s.mem := by
  let freed := ((s.setFlags (Flags.add .q s.regs.rsp 32 s.flags)).setReg .q .rsp
    (s.regs.rsp + 32#64)).setRip (s.rip + 4#64)
  let restored := ((freed.setReg .q .rsp (freed.regs.rsp + 8#64)).setReg .q .rbx
    (freed.mem.readSize .q freed.regs.rsp)).setRip (freed.rip + 1#64)
  have free : step freeFrame s = freed := freeFrame_effect s live
  have restore : step restoreRBX freed = restored := restoreRBX_effect freed live
  have canonicalRestored : canonical (restored.mem.readSize .q restored.regs.rsp) = true := by
    simpa [restored, freed, Cpu.setFlags, Cpu.setReg, Cpu.setRip, Value.writeView, Regs.set,
      BitVec.add_assoc] using returnTarget
  dsimp only
  rw [free, restore, returnCaller_effect restored live canonicalRestored]
  simp [restored, freed, Cpu.setFlags, Cpu.setReg, Cpu.setRip, Value.writeView, Regs.set,
    BitVec.add_assoc, live]

/-- The wrapper publishes precisely the callee's local length on status zero.
On refusal it leaves memory unchanged from the callee return. The stack slot
facts allow the result to be connected to the caller's original stack frame. -/
theorem continuation (s : Cpu) (live : s.ms = none)
    (branchTarget : canonical (s.rip + 13#64) = true)
    (returnTarget : canonical (s.mem.readSize .q (s.regs.rsp + 40#64)) = true)
    (savedSlot : WordDisjoint (s.regs.rsp + 32#64) s.regs.rbx)
    (returnSlot : WordDisjoint (s.regs.rsp + 40#64) s.regs.rbx) :
    let out := afterReadLength s
    out.rip = s.mem.readSize .q (s.regs.rsp + 40#64) ∧ out.ms = none ∧
      out.regs.rax = s.regs.rax ∧ out.regs.rsp = s.regs.rsp + 48#64 ∧
      out.regs.rbx = s.mem.readSize .q (s.regs.rsp + 32#64) ∧
      out.regs.rbp = s.regs.rbp ∧ out.regs.r12 = s.regs.r12 ∧
      out.regs.r13 = s.regs.r13 ∧ out.regs.r14 = s.regs.r14 ∧ out.regs.r15 = s.regs.r15 ∧
      out.mem = (if s.regs.rax = 0#64 then
        s.mem.writeSize .q s.regs.rbx (s.mem.readSize .q (s.regs.rsp + 16#64))
        else s.mem) := by
  dsimp only
  have branchEq := branch_effect s live branchTarget
  by_cases success : s.regs.rax = 0#64
  · let branched := (tested s).setRip (s.rip + 5#64)
    let copied := (branched.setReg .q .rcx (s.mem.readSize .q (s.regs.rsp + 16#64))).setRip
        (branched.rip + 5#64)
    let published := (copied.writeMem .q s.regs.rbx
      (s.mem.readSize .q (s.regs.rsp + 16#64))).setRip (copied.rip + 3#64)
    have load : step loadLength branched = copied := loadLength_effect _ live
    have store : step storeLength copied = published := by
      rw [storeLength_effect copied live]
      simp [copied, branched, tested, published, Cpu.setReg, Value.writeView, Regs.set]
    have keptReturn := readWord_after_other_store s.mem (s.regs.rsp + 40#64) s.regs.rbx
      (s.mem.readSize .q (s.regs.rsp + 16#64)) returnSlot
    have keptRBX := readWord_after_other_store s.mem (s.regs.rsp + 32#64) s.regs.rbx
      (s.mem.readSize .q (s.regs.rsp + 16#64)) savedSlot
    have publishedReturn : canonical (published.mem.readSize .q (published.regs.rsp + 40#64)) = true := by
      change canonical ((s.mem.writeSize .q s.regs.rbx _).readSize .q (s.regs.rsp + 40#64)) = true
      rwa [keptReturn]
    have ⟨rip, stopped, regs, mem⟩ := epilogue published live publishedReturn
    have path : afterReadLength s = step returnCaller (step restoreRBX (step freeFrame published)) := by
      unfold afterReadLength
      have selected : step skipStore (step testStatus s) = branched := by
        rw [branchEq, ite_eq_left success] <;> rfl
      rw [selected]
      change step returnCaller (step restoreRBX (step freeFrame
        (if s.rip + 5#64 = s.rip + 5#64 then step storeLength (step loadLength branched)
         else branched))) = _
      rw [ite_eq_left rfl, load, store]
    rw [path, rip, regs, mem, ite_eq_left success]
    exact ⟨keptReturn, stopped, rfl, rfl, keptRBX, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · let branched := (tested s).setRip (s.rip + 13#64)
    have jumps : s.rip + 13#64 ≠ s.rip + 5#64 := by
      intro h
      apply (by decide : 13#64 ≠ 5#64)
      have strip := congrArg (fun addr => addr - s.rip) h
      simpa only [BitVec.add_comm s.rip, BitVec.add_sub_cancel] using strip
    have ⟨rip, stopped, regs, mem⟩ := epilogue branched live returnTarget
    have path : afterReadLength s = step returnCaller (step restoreRBX (step freeFrame branched)) := by
      unfold afterReadLength
      have selected : step skipStore (step testStatus s) = branched := by
        rw [branchEq, ite_eq_right success] <;> rfl
      rw [selected]
      change step returnCaller (step restoreRBX (step freeFrame
        (if s.rip + 13#64 = s.rip + 5#64 then step storeLength (step loadLength branched)
         else branched))) = _
      rw [ite_eq_right jumps]
    rw [path, rip, regs, mem, ite_eq_right success]
    exact ⟨rfl, stopped, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end Snappy.GetUncompressedLength.X86_64

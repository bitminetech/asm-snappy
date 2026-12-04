import SnappyProofs.UncompressBlock.X86_64PublicLiveEffects

namespace Snappy.UncompressBlock.X86_64

set_option linter.unusedSimpArgs false

open X86

def TransferAgreement (i : Instr) (wanted : List LiveField) (left right : Cpu) : Prop :=
  ValuesAgree (staticUsed i) left right ∧ ExistingAgreement left right wanted (staticSet i)

theorem TransferAgreement.ofReadBefore {site : Site} {wanted : List LiveField} {left right : Cpu}
    (same : ValuesAgree (readBefore site wanted) left right) :
    TransferAgreement site.instruction wanted left right := by
  have all : ValuesAgree (staticUsed site.instruction ++ wanted.filter
      (fun field => !((staticSet site.instruction).contains field))) left right := by
    intro f belongs
    exact same f (by simpa only [readBefore, List.mem_eraseDups] using belongs)
  exact ⟨all.restrict (fun _ belongs => List.mem_append_left _ belongs), ExistingAgreement.ofUsed all⟩

theorem moveTransfer {left right : Cpu} {wanted : List LiveField}
    {dest src : Operand} {width : Size} {len : Nat}
    (ips : left.rip = right.rip) (memory : left.mem = right.mem)
    (running₁ : left.ms = none) (running₂ : right.ms = none)
    (ordinary : scalarLiveSupported ⟨.mov width dest src, len⟩ = true)
    (transfer : TransferAgreement ⟨.mov width dest src, len⟩ wanted left right)
    (continues : (step ⟨.mov width dest src, len⟩ left).ms = none) :
    Synchronized wanted (step ⟨.mov width dest src, len⟩ left)
      (step ⟨.mov width dest src, len⟩ right) := by
  have limbs : segmentFree dest = true ∧ segmentFree src = true := Bool.and_eq_true_iff.mp ordinary
  let target := right.rip + BitVec.ofNat 64 len
  have read : left.readOperand width target src = right.readOperand width target src :=
    liveOperand (transfer.1.restrict (fun _ yes => List.mem_append_right _ yes)) rfl memory limbs.2
  have saved := writeLiveOperand (width := width) (dest := dest)
    (value := right.readOperand width target src) (next := target) ips (running₁.trans running₂.symm)
    memory transfer.2 (transfer.1.restrict (fun _ yes => List.mem_append_left _ yes)) limbs.1
  have moving : left.rip + BitVec.ofNat 64 len = target := congrArg (fun pc => pc + BitVec.ofNat 64 len) ips
  have unlocked : (Op.mov width dest src).lockIllegal = false := liveStepUnlocked running₁ continues
  have good : wellFormed2 dest src = true := by
    cases good : wellFormed2 dest src
    · simp only [step, Cpu.stopped, running₁, Option.isSome_none, Bool.false_eq_true, ite_false,
        unlocked, good, Bool.not_false, ite_true, Cpu.halt] at continues
      contradiction
    · rfl
  simpa only [step, Cpu.stopped, running₁, running₂, Option.isSome_none, Bool.false_eq_true, ite_false,
    unlocked, good, Bool.not_true, moving, target, read] using saved.advance (target := target)

theorem moveExtendTransfer {left right : Cpu} {wanted : List LiveField}
    {extension : MovxKind} {dest : GPR} {src : Operand} {srcWidth into : Size} {len : Nat}
    (ips : left.rip = right.rip) (memory : left.mem = right.mem)
    (running₁ : left.ms = none) (running₂ : right.ms = none)
    (ordinary : scalarLiveSupported ⟨.movx extension into srcWidth dest src, len⟩ = true)
    (transfer : TransferAgreement ⟨.movx extension into srcWidth dest src, len⟩ wanted left right)
    (continues : (step ⟨.movx extension into srcWidth dest src, len⟩ left).ms = none) :
    Synchronized wanted (step ⟨.movx extension into srcWidth dest src, len⟩ left)
      (step ⟨.movx extension into srcWidth dest src, len⟩ right) := by
  let target := right.rip + BitVec.ofNat 64 len
  have read : left.readOperand srcWidth target src = right.readOperand srcWidth target src :=
    liveOperand (transfer.1.restrict (fun _ yes => List.mem_append_right _ yes)) rfl memory ordinary
  let value := match extension with
    | .zero => Value.zext srcWidth (right.readOperand srcWidth target src)
    | .sign => Value.sext srcWidth (right.readOperand srcWidth target src)
  have writes : Synchronized wanted (left.setReg into dest value) (right.setReg into dest value) :=
    ⟨⟨ips, running₁.trans running₂.symm, writeRegisterFields transfer.2⟩, memory⟩
  have moving : left.rip + BitVec.ofNat 64 len = target := congrArg (fun pc => pc + BitVec.ofNat 64 len) ips
  have unlocked : (Op.movx extension into srcWidth dest src).lockIllegal = false := liveStepUnlocked running₁ continues
  cases extension <;>
    simpa only [step, Cpu.stopped, running₁, running₂, Option.isSome_none, Bool.false_eq_true, ite_false,
      unlocked, moving, read, value, target] using writes.advance (target := target)

theorem leaTransfer {left right : Cpu} {wanted : List LiveField}
    {dest : GPR} {address : Ea} {width : Size} {len : Nat}
    (ips : left.rip = right.rip) (memory : left.mem = right.mem)
    (running₁ : left.ms = none) (running₂ : right.ms = none)
    (transfer : TransferAgreement ⟨.lea width dest address, len⟩ wanted left right)
    (continues : (step ⟨.lea width dest address, len⟩ left).ms = none) :
    Synchronized wanted (step ⟨.lea width dest address, len⟩ left)
      (step ⟨.lea width dest address, len⟩ right) := by
  let target := right.rip + BitVec.ofNat 64 len
  have computes : address.offset left target = address.offset right target :=
    liveOffset (transfer.1.restrict (fun _ yes => List.mem_append_right _ yes)) rfl
  have writes : Synchronized wanted (left.setReg width dest (address.offset right target))
      (right.setReg width dest (address.offset right target)) :=
    ⟨⟨ips, running₁.trans running₂.symm, writeRegisterFields transfer.2⟩, memory⟩
  have moving : left.rip + BitVec.ofNat 64 len = target := congrArg (fun pc => pc + BitVec.ofNat 64 len) ips
  have unlocked : (Op.lea width dest address).lockIllegal = false := liveStepUnlocked running₁ continues
  simpa only [step, Cpu.stopped, running₁, running₂, Option.isSome_none, Bool.false_eq_true,
    ite_false, unlocked, moving, computes, target] using writes.advance (target := target)

theorem conditionalTransfer {left right : Cpu} {wanted : List LiveField}
    {condition : Cc} {disp : Val} {len : Nat}
    (ips : left.rip = right.rip) (memory : left.mem = right.mem)
    (running₁ : left.ms = none) (running₂ : right.ms = none)
    (ordinary : branchAllowed condition = true)
    (transfer : TransferAgreement ⟨.jcc condition disp, len⟩ wanted left right) :
    Synchronized wanted (step ⟨.jcc condition disp, len⟩ left)
      (step ⟨.jcc condition disp, len⟩ right) := by
  have conditionSame := sameCondition ordinary transfer.1
  let target := right.rip + BitVec.ofNat 64 len
  have moving : left.rip + BitVec.ofNat 64 len = target := congrArg (fun pc => pc + BitVec.ofNat 64 len) ips
  have same : Synchronized wanted left right :=
    ⟨⟨ips, running₁.trans running₂.symm, existingOfNoKills transfer.2⟩, memory⟩
  simp only [step, Cpu.stopped, running₁, running₂, Option.isSome_none, Bool.false_eq_true, ite_false, Op.lockIllegal, Op.anyLocked, Op.eas, List.any_nil]
  change Synchronized wanted
    (if condition.eval left.flags then left.setRipChecked ((left.rip + BitVec.ofNat 64 len) + disp)
      else left.setRip (left.rip + BitVec.ofNat 64 len))
    (if condition.eval right.flags then right.setRipChecked (target + disp) else right.setRip target)
  rw [conditionSame, moving]
  split
  · exact same.branch
  · exact same.advance

theorem relativeTransfer {left right : Cpu} {wanted : List LiveField} {disp : Val} {len : Nat}
    (ips : left.rip = right.rip) (memory : left.mem = right.mem)
    (running₁ : left.ms = none) (running₂ : right.ms = none)
    (transfer : TransferAgreement ⟨.jmp (.rel disp), len⟩ wanted left right) :
    Synchronized wanted (step ⟨.jmp (.rel disp), len⟩ left)
      (step ⟨.jmp (.rel disp), len⟩ right) := by
  have same : Synchronized wanted left right :=
    ⟨⟨ips, running₁.trans running₂.symm, existingOfNoKills transfer.2⟩, memory⟩
  simpa [step, Cpu.stopped, running₁, running₂, Op.lockIllegal, Op.anyLocked, Op.eas, ips] using
    same.branch (target := right.rip + BitVec.ofNat 64 len + disp)

theorem returnTransfer {left right : Cpu} {len : Nat}
    (ips : left.rip = right.rip) (memory : left.mem = right.mem)
    (running₁ : left.ms = none) (running₂ : right.ms = none)
    (transfer : TransferAgreement ⟨.ret, len⟩ [] left right) :
    Synchronized [] (step ⟨.ret, len⟩ left) (step ⟨.ret, len⟩ right) := by
  have stack := transfer.1.reg (r := .rsp) (by simp [staticUsed])
  simp only [step, Cpu.stopped, running₁, running₂, Option.isSome_none, Bool.false_eq_true,
    ite_false, Op.lockIllegal, Op.anyLocked, Op.eas, List.any_nil, Bool.false_and, Cpu.readMem, memory, stack]
  let target := right.mem.readSize .q (right.regs.get .rsp)
  let update (s : Cpu) := { s.setReg .q .rsp (right.regs.get .rsp + 8) with rip := target }
  let error := MsErr.unimplemented "non-canonical return address (#GP(0) in hardware)"
  change Synchronized [] (if canonical target then update left else left.halt error)
    (if canonical target then update right else right.halt error)
  by_cases admitted : canonical target = true
  · simp only [ite_eq_left admitted]
    exact ⟨⟨rfl, running₁.trans running₂.symm, by simp⟩, memory⟩
  · simp only [ite_eq_right admitted]
    exact (show Synchronized [] left right from ⟨⟨ips, running₁.trans running₂.symm, by simp⟩, memory⟩).halt

end Snappy.UncompressBlock.X86_64

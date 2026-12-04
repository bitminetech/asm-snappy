import SnappyProofs.UncompressBlock.X86_64PublicLiveAccess

namespace Snappy.UncompressBlock.X86_64

open X86

structure Synchronized (needed : List LiveField) (left right : Cpu) : Prop where
  registers : LiveAgreement needed left right
  memory : left.mem = right.mem

theorem Synchronized.advance {before₁ before₂ : Cpu} {needed : List LiveField} {target : Val}
    (paired : Synchronized needed before₁ before₂) :
    Synchronized needed (before₁.setRip target) (before₂.setRip target) :=
  ⟨⟨rfl, paired.registers.2.1, paired.registers.2.2⟩, paired.memory⟩

theorem Synchronized.halt {before₁ before₂ : Cpu} {needed : List LiveField} {reason : MsErr}
    (paired : Synchronized needed before₁ before₂) :
    Synchronized needed (before₁.halt reason) (before₂.halt reason) := by
  have status := paired.registers.2.1
  cases mode : before₁.ms with
  | none =>
    have other : before₂.ms = none := status.symm.trans mode
    simp only [Cpu.halt, mode, other]
    exact ⟨⟨paired.registers.1, rfl, by intro f listed; cases f <;> exact paired.registers.2.2 _ listed⟩, paired.memory⟩
  | some err =>
    have other : before₂.ms = some err := status.symm.trans mode
    simpa only [Cpu.halt, mode, other] using paired

theorem Synchronized.branch {before₁ before₂ : Cpu} {needed : List LiveField} {target : Val}
    (paired : Synchronized needed before₁ before₂) :
    Synchronized needed (before₁.setRipChecked target) (before₂.setRipChecked target) := by
  unfold Cpu.setRipChecked
  split
  · exact paired.advance
  · exact paired.halt

theorem LiveAgreement.readControl {fields : List LiveField} {left right : Cpu} (same : LiveAgreement fields left right)
    (pc : Val → Val) : pc left.rip = pc right.rip := congrArg pc same.1

theorem sameCondition {left right : Cpu} {cc : Cc} (allowed : branchAllowed cc = true)
    (same : ValuesAgree (conditionUsed cc) left right) :
    cc.eval left.flags = cc.eval right.flags := by
  cases cc <;> try contradiction
  case b => exact same.carry (by simp [conditionUsed])
  case ae => exact congrArg Bool.not (same.carry (by simp [conditionUsed]))
  case e => exact same.zero (by simp [conditionUsed])
  case ne => exact congrArg Bool.not (same.zero (by simp [conditionUsed]))
  case a =>
    have major := same.carry (by simp [conditionUsed])
    have minor := same.zero (by simp [conditionUsed])
    simp only [Cc.eval, major, minor]

def ExistingAgreement (before₁ before₂ : Cpu) (needed killed : List LiveField) : Prop :=
  ∀ field ∈ needed, field ∉ killed → field.value before₁ = field.value before₂

theorem ExistingAgreement.ofUsed {before₁ before₂ : Cpu} {needed killed uses : List LiveField}
    (same : ValuesAgree (uses ++ needed.filter (fun f => !(killed.contains f))) before₁ before₂) :
    ExistingAgreement before₁ before₂ needed killed := by
  intro f known unchanged
  exact same f (List.mem_append_right _ (List.mem_filter.mpr ⟨known, by simpa using unchanged⟩))

theorem existingOfNoKills {before₁ before₂ : Cpu} {needed : List LiveField}
    (same : ExistingAgreement before₁ before₂ needed []) : ValuesAgree needed before₁ before₂ :=
  fun field member => same field member (by simp)

private theorem setRegFull {before₁ before₂ : Cpu} {width : Size} {r : GPR} {value : Val}
    {high : Bool} (full : wholeRegister width high = true) :
    (before₁.setReg width r value high).regs.get r = (before₂.setReg width r value high).regs.get r := by
  cases high <;> cases width <;> try contradiction
  all_goals simp [Cpu.setReg, Value.writeView]

theorem writeRegisterFields {before₁ before₂ : Cpu} {needed : List LiveField}
    {width : Size} {dest : GPR} {high : Bool} {value : Val}
    (same : ExistingAgreement before₁ before₂ needed (destinationSet width (.reg dest high))) :
    ValuesAgree needed (before₁.setReg width dest value high) (before₂.setReg width dest value high) := by
  intro f listed
  cases f with
  | reg reg =>
    by_cases sameReg : reg = dest
    · subst reg
      by_cases entire : wholeRegister width high = true
      · exact setRegFull entire
      · have old := same (.reg dest) listed (by simp [destinationSet, entire])
        change before₁.regs.get dest = before₂.regs.get dest at old
        simp only [LiveField.value, Cpu.setReg, Regs.get_set_same, old]
    · have unchanged : LiveField.reg reg ∉ destinationSet width (.reg dest high) := by
        unfold destinationSet
        split <;> simp_all
      have old := same (.reg reg) listed unchanged
      change before₁.regs.get reg = before₂.regs.get reg at old
      simp only [LiveField.value, Cpu.setReg, Regs.get_set_ne _ _ _ _ (Ne.symm sameReg), old]
  | carry =>
    exact same .carry listed (by unfold destinationSet; split <;> simp)
  | zero =>
    exact same .zero listed (by unfold destinationSet; split <;> simp)

theorem writeLiveOperand {before₁ before₂ : Cpu} {needed : List LiveField}
    {width : Size} {dest : Operand} {value next : Val} (ips : before₁.rip = before₂.rip)
    (running : before₁.ms = before₂.ms) (memory : before₁.mem = before₂.mem)
    (retained : ExistingAgreement before₁ before₂ needed (destinationSet width dest))
    (sameAddress : ValuesAgree (destinationUsed width dest) before₁ before₂)
    (ordinary : segmentFree dest = true) :
    Synchronized needed (before₁.writeOperand width next dest value)
      (before₂.writeOperand width next dest value) := by
  cases dest with
  | reg g high =>
    exact ⟨⟨ips, running, writeRegisterFields retained⟩, memory⟩
  | imm v =>
    exact (show Synchronized needed before₁ before₂ from
      ⟨⟨ips, running, existingOfNoKills retained⟩, memory⟩).halt
  | mem ea =>
    have segment : ea.seg = none := by
      have h := (Bool.and_eq_true_iff.mp ordinary).1
      cases option : ea.seg <;> simp [option] at h ⊢
    have addr := liveAddress sameAddress (next₁ := next) (next₂ := next) rfl segment
    have sameMem : (before₁.writeMem width (ea.addr before₁ next) value).mem =
        (before₂.writeMem width (ea.addr before₂ next) value).mem := by simp only [Cpu.writeMem, addr, memory]
    exact ⟨⟨ips, running, existingOfNoKills retained⟩, sameMem⟩

end Snappy.UncompressBlock.X86_64

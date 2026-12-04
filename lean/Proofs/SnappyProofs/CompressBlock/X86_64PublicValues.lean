import SnappyProofs.CompressBlock.X86_64Liveness

namespace Snappy.CompressBlock.X86_64

open X86

def AgreeRegs (regs : List GPR) (s t : Cpu) : Prop :=
  ∀ r ∈ regs, s.regs.get r = t.regs.get r

def AgreeFlag (keep : Bool × Bool) (a b : Flags) : Prop :=
  (keep.1 = true → a.cf = b.cf) ∧ (keep.2 = true → a.zf = b.zf)

def AddrSupported (address : Ea) : Prop := address.seg = none

theorem AgreeRegs.append_left {a b : List GPR} {s t : Cpu} (agree : AgreeRegs (a ++ b) s t) :
    AgreeRegs a s t := fun r member => agree r (List.mem_append_left _ member)

theorem AgreeRegs.append_right {a b : List GPR} {s t : Cpu} (agree : AgreeRegs (a ++ b) s t) :
    AgreeRegs b s t := fun r member => agree r (List.mem_append_right _ member)

theorem ea_same_offset {address : Ea} {s t : Cpu} {pc : Val}
    (agrees : AgreeRegs (eaRegs address) s t) :
    address.offset s pc = address.offset t pc := by
  unfold Ea.offset
  split
  · rfl
  · have sameBase :
        (match address.base with | some r => s.regs.get r | none => 0) =
          (match address.base with | some r => t.regs.get r | none => 0) := by
      cases present : address.base with
      | none => rfl
      | some r =>
        exact agrees r (by simp [eaRegs, present])
    have sameIndex :
        (match address.index with | some r => s.regs.get r * address.scale.toVal | none => 0) =
          (match address.index with | some r => t.regs.get r * address.scale.toVal | none => 0) := by
      cases present : address.index with
      | none => rfl
      | some r =>
        change s.regs.get r * address.scale.toVal = t.regs.get r * address.scale.toVal
        rw [agrees r (by simp [eaRegs, present])]
    have combined := congrArg (fun value : Val => value + address.disp)
      (Eq.trans
        (congrArg (fun base : Val =>
          base + (match address.index with | some r => s.regs.get r * address.scale.toVal | none => 0)) sameBase)
        (congrArg (fun index : Val =>
          (match address.base with | some r => t.regs.get r | none => 0) + index) sameIndex))
    exact combined

theorem ea_same_address {address : Ea} {s t : Cpu} {pc : Val}
    (segment : AddrSupported address) (agrees : AgreeRegs (eaRegs address) s t) :
    address.addr s pc = address.addr t pc := by
  unfold AddrSupported at segment
  unfold Ea.addr
  rw [segment]
  exact ea_same_offset agrees

theorem branch_condition_agrees {cc : Cc} {jump : Val} {a b : Flags}
    (covered : cc ∈ [Cc.b, .ae, .e, .ne, .a, .be]) (same : AgreeFlag (requiredCondition (.jcc cc jump)) a b) :
    cc.eval a = cc.eval b := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at covered
  rcases covered with rfl | rfl | rfl | rfl | rfl | rfl
  · exact same.1 rfl
  · exact congrArg Bool.not (same.1 rfl)
  · exact same.2 rfl
  · exact congrArg Bool.not (same.2 rfl)
  · change (!a.cf && !a.zf) = (!b.cf && !b.zf)
    rw [same.1 rfl, same.2 rfl]
  · change (a.cf || a.zf) = (b.cf || b.zf)
    rw [same.1 rfl, same.2 rfl]

theorem readN_of_equal_lanes {a b : Mem} {address : Val} {size : Size}
    (equal : ∀ i < size.bytes, a.read (address + BitVec.ofNat 64 i) = b.read (address + BitVec.ofNat 64 i)) :
    a.readSize size address = b.readSize size address :=
  Mem.readN_congr a b address size.bytes equal

def UnsegmentedOperand : Operand → Prop
  | .mem ea => AddrSupported ea
  | _ => True

def SameOperandMemory (s t : Cpu) (next : Val) (size : Size) : Operand → Prop
  | .mem ea => s.mem.readSize size (ea.addr s next) = t.mem.readSize size (ea.addr s next)
  | _ => True

theorem operand_value_agrees {operand : Operand} {s t : Cpu} {next : Val} {size : Size}
    (unsegmented : UnsegmentedOperand operand) (regs : AgreeRegs (operandRegs operand) s t)
    (agrees : SameOperandMemory s t next size operand) :
    s.readOperand size next operand = t.readOperand size next operand := by
  cases operand with
  | imm _ => rfl
  | reg r high =>
    have register := regs r (by simp [operandRegs])
    change (if high then Value.readHigh8 (s.regs.get r) else Value.trunc size (s.regs.get r)) =
      (if high then Value.readHigh8 (t.regs.get r) else Value.trunc size (t.regs.get r))
    rw [register]
  | mem address =>
    have addressEq := ea_same_address unsegmented regs (pc := next)
    change s.mem.readSize size (address.addr s next) = t.mem.readSize size (address.addr t next)
    rw [← addressEq]
    exact agrees

theorem branch_retirement_agrees {cc : Cc} {s t : Cpu} {jump : Val} {len : Nat}
    (left : s.ms = none) (right : t.ms = none) (pc : s.rip = t.rip)
    (covered : cc ∈ [Cc.b, .ae, .e, .ne, .a, .be])
    (flags : AgreeFlag (requiredCondition (.jcc cc jump)) s.flags t.flags) :
    (step ⟨.jcc cc jump, len⟩ s).rip = (step ⟨.jcc cc jump, len⟩ t).rip := by
  have branchValue : cc.eval s.flags = cc.eval t.flags := branch_condition_agrees covered flags
  simp only [step, Cpu.stopped, left, right, Option.isSome_none, Bool.false_eq_true, ↓reduceIte,
    Op.lockIllegal]
  rw [branchValue]
  by_cases take : cc.eval t.flags = true
  · simp only [take, ↓reduceIte, Cpu.setRipChecked]
    simp [pc, Cpu.halt, left, right]
    split <;> rfl
  · simp only [take, Cpu.setRip]
    exact congrArg (· + BitVec.ofNat 64 len) pc

end Snappy.CompressBlock.X86_64

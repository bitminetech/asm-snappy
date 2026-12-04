import SnappyProofs.UncompressBlock.X86_64PublicLivePolicy

namespace Snappy.UncompressBlock.X86_64

open X86

abbrev ValuesAgree (fields : List LiveField) (left right : Cpu) : Prop :=
  ∀ field ∈ fields, field.value left = field.value right

theorem ValuesAgree.restrict {first next : List LiveField} {left right : Cpu}
    (same : ValuesAgree first left right) (included : ∀ f ∈ next, f ∈ first) :
    ValuesAgree next left right := fun f belongs => same f (included f belongs)

theorem ValuesAgree.reg {fields : List LiveField} {left right : Cpu}
    (same : ValuesAgree fields left right) {r : GPR} (listed : LiveField.reg r ∈ fields) :
    left.regs.get r = right.regs.get r :=
  same (.reg r) listed

theorem ValuesAgree.carry {fields : List LiveField} {left right : Cpu}
    (same : ValuesAgree fields left right) (listed : LiveField.carry ∈ fields) :
    left.flags.cf = right.flags.cf := by
  have value := same .carry listed
  cases c : left.flags.cf <;> cases d : right.flags.cf <;> simp [LiveField.value, c, d] at value ⊢

theorem ValuesAgree.zero {fields : List LiveField} {left right : Cpu}
    (same : ValuesAgree fields left right) (listed : LiveField.zero ∈ fields) :
    left.flags.zf = right.flags.zf := by
  have value := same .zero listed
  cases c : left.flags.zf <;> cases d : right.flags.zf <;> simp [LiveField.value, c, d] at value ⊢

theorem liveOffset {left right : Cpu} {ea : Ea} {next₁ next₂ : Val}
    (same : ValuesAgree (addressesUsed ea) left right) (rip : next₁ = next₂) :
    ea.offset left next₁ = ea.offset right next₂ := by
  rw [rip]
  cases h : ea.ripRel
  · have base (r : GPR) (isBase : ea.base = some r) : left.regs.get r = right.regs.get r :=
      same.reg (by simp [addressesUsed, isBase])
    have index (r : GPR) (isIndex : ea.index = some r) : left.regs.get r = right.regs.get r :=
      same.reg (by simp [addressesUsed, isIndex])
    cases b : ea.base <;> cases i : ea.index <;> simp [Ea.offset, h, b, i, base, index]
  · simp [Ea.offset, h]

theorem liveAddress {left right : Cpu} {ea : Ea} {next₁ next₂ : Val}
    (same : ValuesAgree (addressesUsed ea) left right) (rip : next₁ = next₂) (ordinary : ea.seg = none) :
    ea.addr left next₁ = ea.addr right next₂ := by
  simpa only [Ea.addr, ordinary] using liveOffset same rip

theorem liveOperand {left right : Cpu} {operand : Operand} {width : Size} {next₁ next₂ : Val}
    (same : ValuesAgree (operandUsed operand) left right) (rip : next₁ = next₂)
    (memory : left.mem = right.mem) (ordinary : segmentFree operand = true) :
    left.readOperand width next₁ operand = right.readOperand width next₂ operand := by
  cases operand with
  | imm value => rfl
  | reg r high =>
    have previous := same.reg (r := r) (by simp [operandUsed])
    simp only [Cpu.readOperand, Cpu.getReg, previous]
  | mem ea =>
    have segment : ea.seg = none := by
      have h := (Bool.and_eq_true_iff.mp ordinary).1
      cases option : ea.seg <;> simp [option] at h ⊢
    have address := liveAddress same rip segment
    simp only [Cpu.readOperand, Cpu.readMem, address, memory]

end Snappy.UncompressBlock.X86_64

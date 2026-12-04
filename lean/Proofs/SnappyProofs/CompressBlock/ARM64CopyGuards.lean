import SnappyProofs.CompressBlock.ARM64EmitFrame
import SnappyProofs.CompressBlock.ARM64Search

namespace Snappy.CompressBlock.ARM64
open Arm64

/-- The four comparisons that select a copy fragment or its final tag. -/
inductive CopyCheck where
  | fullFragment
  | finalFragment
  | shortLength
  | shortOffset

def CopyCheck.site : CopyCheck → Nat
  | .fullFragment => 86
  | .finalFragment => 93
  | .shortLength => 99
  | .shortOffset => 101

def CopyCheck.reg : CopyCheck → Reg
  | .shortOffset => .x16
  | _ => .x17

def CopyCheck.threshold : CopyCheck → BitVec 12
  | .fullFragment => 68
  | .finalFragment => 64
  | .shortLength => 12
  | .shortOffset => 2048

def CopyCheck.condition : CopyCheck → CondCode
  | .fullFragment => .CC
  | .finalFragment => .LS
  | _ => .CS

def CopyCheck.displacement : CopyCheck → Addr
  | .fullFragment => 24
  | .finalFragment => 20
  | .shortLength => 44
  | .shortOffset => 36

def CopyCheck.taken (kind : CopyCheck) (operand : Addr) : Prop :=
  match kind with
  | .fullFragment => operand.toNat < 68
  | .finalFragment => operand.toNat ≤ 64
  | .shortLength => 12 ≤ operand.toNat
  | .shortOffset => 2048 ≤ operand.toNat

instance (kind : CopyCheck) (operand : Addr) : Decidable (kind.taken operand) := by
  cases kind <;> unfold CopyCheck.taken <;> infer_instance

private def CopyCheck.compare (kind : CopyCheck) : Instr :=
  .addSubImm .W64 .SUBS .xzr kind.reg kind.threshold false

private def CopyCheck.branch (kind : CopyCheck) : Instr :=
  .bCond kind.condition kind.displacement

private theorem conditions (kind : CopyCheck) (operand : Addr) :
    ConditionHolds kind.condition (evalAddSub .W64 .SUBS operand
      (kind.threshold.zeroExtend 64) none).2.get! = decide (kind.taken operand) := by
  cases kind with
  | fullFragment =>
    change Bool.not (evalAddSub .W64 .SUBS operand 68#64 none).2.get!.c = decide (operand.toNat < 68)
    rw [Snappy.ReadLength.ARM64.compare_carry]
    by_cases h : operand.toNat < 68
    · rw [decide_eq_false (by change ¬68 ≤ operand.toNat; omega), decide_eq_true h]
      rfl
    · rw [decide_eq_true (by change 68 ≤ operand.toNat; omega), decide_eq_false h]
      rfl
  | finalFragment =>
    change Bool.not ((evalAddSub .W64 .SUBS operand 64#64 none).2.get!.c &&
      !(evalAddSub .W64 .SUBS operand 64#64 none).2.get!.z) = decide (operand.toNat ≤ 64)
    rw [Snappy.ReadLength.ARM64.compare_carry, compare_zero]
    by_cases h : operand.toNat ≤ 64
    · rw [decide_eq_true h]
      by_cases eq : operand = 64#64
      · rw [eq]
        decide +kernel
      · have below : operand.toNat < 64 := by
          have notEqual : operand.toNat ≠ 64 := fun ints => eq (BitVec.eq_of_toNat_eq ints)
          omega
        rw [decide_eq_false (by change ¬64 ≤ operand.toNat; omega)]
        rfl
    · rw [decide_eq_false h, decide_eq_true (by change 64 ≤ operand.toNat; omega)]
      have different : operand ≠ 64#64 := by
        intro same
        rw [same] at h
        exact h (by decide)
      rw [beq_eq_false_iff_ne.mpr different]
      rfl
  | shortLength =>
    change (evalAddSub .W64 .SUBS operand 12#64 none).2.get!.c = decide (12 ≤ operand.toNat)
    exact Snappy.ReadLength.ARM64.compare_carry operand 12#64
  | shortOffset =>
    change (evalAddSub .W64 .SUBS operand 2048#64 none).2.get!.c = decide (2048 ≤ operand.toNat)
    exact Snappy.ReadLength.ARM64.compare_carry operand 2048#64

private def CopyCheck.here (kind : CopyCheck) : Fin Image.arm64Words.length :=
  ⟨kind.site, by cases kind <;> rw [Image.arm64_size] <;> decide⟩

private def CopyCheck.next (kind : CopyCheck) : Fin Image.arm64Words.length :=
  ⟨kind.site + 1, by cases kind <;> rw [Image.arm64_size] <;> decide⟩

private theorem CopyCheck.decodeHere (kind : CopyCheck) :
    decode Image.arm64Words[kind.here] = some kind.compare := by
  cases kind <;> decide +kernel

private theorem CopyCheck.decodeNext (kind : CopyCheck) :
    decode Image.arm64Words[kind.next] = some kind.branch := by
  cases kind <;> decide +kernel

/-- A comparison and branch retire from the linked copy encoder and
take the exact threshold decision on the unsigned remaining length
or offset. -/
theorem copy_guard (kind : CopyCheck) {base : Addr} {s : State} (loaded : HasImage base s.mem)
    (running : s.status = .Running) (pc : s.pc = base + BitVec.ofNat 64 (4 * kind.site)) :
    ∃ st, CountedEmitSteps base s st 2 ∧ st.mem = s.mem ∧ st.status = .Running ∧
      st.regs = s.regs ∧ st.pc =
        (if kind.taken (s.readReg64 kind.reg)
          then s.pc + 4#64 + kind.displacement else s.pc + 8#64) := by
  let flags := (evalAddSub .W64 .SUBS (s.readReg64 kind.reg) (kind.threshold.zeroExtend 64) none).2.get!
  let compared := (s.setPState flags).advancePC
  have cmp : EmitStep base s compared := emitAt (s := s) loaded running pc kind.decodeHere (by cases kind <;> decide +kernel)
  have nextPC : compared.pc = base + BitVec.ofNat 64 (4 * kind.next.val) := by
    change s.pc + 4#64 = base + BitVec.ofNat 64 (4 * (kind.site + 1))
    rw [pc, BitVec.add_assoc, Nat.mul_add, BitVec.ofNat_add]
  let finish := compared.setPC
    (if kind.taken (s.readReg64 kind.reg) then s.pc + 4#64 + kind.displacement else s.pc + 8#64)
  have branch := emitAt (s := compared) loaded running nextPC kind.decodeNext (by cases kind <;> decide +kernel)
  have branchEval : (program base).evalInst kind.branch compared = finish := by
    change (if ConditionHolds kind.condition flags then
      compared.setPC (s.pc + 4#64 + kind.displacement) else compared.advancePC) = _
    have proceed : compared.advancePC = compared.setPC (s.pc + 8#64) := by
      change compared.setPC (s.pc + 4#64 + 4#64) = _
      rw [BitVec.add_assoc]
      rfl
    rw [proceed, conditions]
    simp [finish]
    split <;> rfl
  rw [branchEval] at branch
  exact ⟨finish, .step cmp (.step branch (.refl _)), rfl, running, rfl, rfl⟩

end Snappy.CompressBlock.ARM64

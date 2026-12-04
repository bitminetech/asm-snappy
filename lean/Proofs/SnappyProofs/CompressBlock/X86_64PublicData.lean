import SnappyProofs.CompressBlock.X86_64PublicValues

namespace Snappy.CompressBlock.X86_64

open X86

def kindOperands : Op → List Operand
  | .mov _ dst src | .bin .cmp _ dst src => [dst, src]
  | .movx _ _ _ _ src => [src]
  | _ => []

def unsegmented : Operand → Bool
  | .mem ea => ea.seg.isNone
  | _ => true

def addressRegs : Operand → List GPR
  | .mem ea => eaRegs ea
  | _ => []

set_option maxRecDepth 65536 in
set_option maxHeartbeats 12000000 in
theorem linked_addresses_static : sites.all (fun site =>
    (kindOperands site.instruction.op).all (fun op =>
      unsegmented op && (addressRegs op).all (offsetUses site.offset)) &&
      match site.instruction.op with
      | .push _ _ | .pop _ _ | .ret => offsetUses site.offset .rsp
      | _ => true) = true := by
  decide +kernel

def PublicRegs (offset : Nat) (s t : Cpu) : Prop :=
  ∀ reg, offsetUses offset reg = true → s.regs.get reg = t.regs.get reg

theorem public_address_operand {op : Operand} {offset : Nat} {s t : Cpu} {next : Val}
    (same : PublicRegs offset s t) (segment : unsegmented op = true)
    (args : List.all (addressRegs op) (offsetUses offset) = true) :
    ∀ width, readOperandAccess width s next op = readOperandAccess width t next op := by
  intro width
  cases op with
  | imm _ | reg _ _ => rfl
  | mem a =>
    have segmentNone : AddrSupported a := by
      unfold AddrSupported
      cases ha : a.seg with
      | none => rfl
      | some seg => simp [unsegmented, ha] at segment
    have agrees : AgreeRegs (eaRegs a) s t := by
      intro reg known
      exact same reg (List.all_eq_true.mp args reg known)
    have atSame := ea_same_address segmentNone agrees (pc := next)
    change [Access.read (a.addr s next) width.bytes] = [Access.read (a.addr t next) width.bytes]
    rw [atSame]

private theorem memAddress_of_equalReads {a : Ea} {s t : Cpu} {next : Val}
    (agrees : readOperandAccess .b s next (.mem a) = readOperandAccess .b t next (.mem a)) :
    a.addr s next = a.addr t next := by
  change [Access.read (a.addr s next) 1] = [Access.read (a.addr t next) 1] at agrees
  exact (Access.read.inj (List.cons.inj agrees).1).1

theorem Site.dataIndependent {site : Site} {s t : Cpu}
    (known : site ∈ sites) (pc : s.rip = t.rip)
    (same : PublicRegs site.offset s t) :
    site.dataAccesses s = site.dataAccesses t := by
  have linked := Bool.and_eq_true_iff.mp (List.all_eq_true.mp linked_addresses_static site known)
  let op := site.instruction.op
  have separated : ∀ o ∈ kindOperands op, unsegmented o = true :=
    fun o h => (Bool.and_eq_true_iff.mp (List.all_eq_true.mp linked.1 o h)).1
  have validRegs : ∀ o ∈ kindOperands op, (addressRegs o).all (offsetUses site.offset) = true :=
    fun o h => (Bool.and_eq_true_iff.mp (List.all_eq_true.mp linked.1 o h)).2
  let next := t.rip + BitVec.ofNat 64 site.instruction.len
  have equalReads (operand : Operand) (member : operand ∈ kindOperands op) (width : Size) :
      readOperandAccess width s next operand = readOperandAccess width t next operand :=
    public_address_operand same (separated operand member) (validRegs operand member) width
  have equalAddress (a : Ea) (member : .mem a ∈ kindOperands op) :
      a.addr s next = a.addr t next :=
    memAddress_of_equalReads (equalReads (.mem a) member .b)
  have stackAgree (needs : offsetUses site.offset .rsp = true) : s.regs.rsp = t.regs.rsp := same .rsp needs
  cases instruction : site.instruction.op <;> simp only [Site.dataAccesses, instruction, pc]
  case mov width dst src =>
    have srcKnown : src ∈ kindOperands op := by simp [op, instruction, kindOperands]
    cases dst with
    | imm v | reg r high => exact equalReads src srcKnown width
    | mem a =>
      have dstKnown : .mem a ∈ kindOperands op := by simp [op, instruction, kindOperands]
      exact (congrArg (fun reads => reads ++ [Access.write (a.addr s next) width.bytes])
        (equalReads src srcKnown width)).trans
        (congrArg (fun addr => readOperandAccess width t next src ++ [Access.write addr width.bytes])
          (equalAddress a dstKnown))
  case movx _ _ width _ src =>
    exact equalReads src (by simp [op, instruction, kindOperands]) width
  case bin k width dst src =>
    cases k <;> try rfl
    case cmp =>
      exact (congrArg (· ++ readOperandAccess width s next src)
        (equalReads dst (by simp [op, instruction, kindOperands]) width)).trans
        (congrArg (readOperandAccess width t next dst ++ ·)
          (equalReads src (by simp [op, instruction, kindOperands]) width))
  case push _ _ =>
    rw [stackAgree (by simpa only [instruction] using linked.2)]
  case pop _ _ =>
    rw [stackAgree (by simpa only [instruction] using linked.2)]
  case ret =>
    rw [stackAgree (by simpa only [instruction] using linked.2)]

end Snappy.CompressBlock.X86_64

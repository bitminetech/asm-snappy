import SnappyProofs.CompressBlock.X86_64PublicData

namespace Snappy.CompressBlock.X86_64

open X86

inductive ScalarOp where
  | move (size : Size) (dst : GPR) (src : Operand)
  | store (size : Size) (dst : Ea) (src : Operand)
  | extend (dstSize srcSize : Size) (dst : GPR) (src : Operand)
  | add (size : Size) (dst : GPR) (src : Operand)
  | sub (size : Size) (dst : GPR) (src : Operand)
  | bitOr (size : Size) (dst : GPR) (src : Operand)
  | zero (dst : GPR)
  | compare (size : Size) (src1 src2 : Operand)
  | test (size : Size) (src1 src2 : GPR)
  | inc (size : Size) (dst : GPR)
  | dec (size : Size) (dst : GPR)
  | shift (left : Bool) (size : Size) (dst : GPR) (amount : ShiftAmt)
  | address (size : Size) (dst : GPR) (ea : Ea)
  | imul (size : Size) (dst src : GPR) (value : Val)
  | save (reg : GPR)
  | restore (reg : GPR)
  | jump (displacement : Val)
  | branch (cc : Cc) (displacement : Val)
  | ret

def ScalarOp.encode : ScalarOp → Op
  | .move size dst src => .mov size (.reg dst) src
  | .store size dst src => .mov size (.mem dst) src
  | .extend ds ss dst src => .movx .zero ds ss dst src
  | .add size dst src => .bin .add size (.reg dst) src
  | .sub size dst src => .bin .sub size (.reg dst) src
  | .bitOr size dst src => .bin .or size (.reg dst) src
  | .zero dst => .bin .xor .d (.reg dst) (.reg dst)
  | .compare size left right => .bin .cmp size left right
  | .test size left right => .bin .test size (.reg left) (.reg right)
  | .inc size dst => .un .inc size (.reg dst)
  | .dec size dst => .un .dec size (.reg dst)
  | .shift left size dst amount => .shift (if left then .shl else .shr) size (.reg dst) amount
  | .address size dst ea => .lea size dst ea
  | .imul size dst src value => .imulr size dst (.reg src) (some value)
  | .save reg => .push .q (.reg reg)
  | .restore reg => .pop .q (.reg reg)
  | .jump displacement => .jmp (.rel displacement)
  | .branch cc displacement => .jcc cc displacement
  | .ret => .ret

def ScalarOp.parse : Op → Option ScalarOp
  | .mov size (.reg dst false) src => some (.move size dst src)
  | .mov size (.mem dst) src => some (.store size dst src)
  | .movx .zero ds ss dst src => some (.extend ds ss dst src)
  | .bin .add size (.reg dst false) src => some (.add size dst src)
  | .bin .sub size (.reg dst false) src => some (.sub size dst src)
  | .bin .or size (.reg dst false) src => some (.bitOr size dst src)
  | .bin .xor .d (.reg dst false) (.reg src false) => if dst == src then some (.zero dst) else none
  | .bin .cmp size left right => some (.compare size left right)
  | .bin .test size (.reg left false) (.reg right false) => some (.test size left right)
  | .un .inc size (.reg dst false) => some (.inc size dst)
  | .un .dec size (.reg dst false) => some (.dec size dst)
  | .shift .shl size (.reg dst false) amount => some (.shift true size dst amount)
  | .shift .shr size (.reg dst false) amount => some (.shift false size dst amount)
  | .lea size dst ea => some (.address size dst ea)
  | .imulr size dst (.reg src false) (some value) => some (.imul size dst src value)
  | .push .q (.reg reg false) => some (.save reg)
  | .pop .q (.reg reg false) => some (.restore reg)
  | .jmp (.rel displacement) => some (.jump displacement)
  | .jcc cc displacement => some (.branch cc displacement)
  | .ret => some .ret
  | _ => none

def supportedBranch : Cc → Bool
  | .b | .ae | .e | .ne | .a | .be => true
  | _ => false

def ScalarOp.valid : ScalarOp → Bool
  | .move _ _ (.mem ea) | .extend _ _ _ (.mem ea) => ea.seg.isNone
  | .store _ ea src => ea.seg.isNone && !src.isMem
  | .compare _ lhs rhs => wellFormed2 lhs rhs && unsegmented lhs && unsegmented rhs
  | .add _ _ src | .sub _ _ src | .bitOr _ _ src => !src.isMem
  | .restore reg => !(reg == .rsp)
  | .imul size _ _ _ => imulrEncodable size
  | .branch cc _ => supportedBranch cc
  | _ => true

set_option maxRecDepth 65536 in
set_option maxHeartbeats 12000000 in
theorem linked_scalar_profile : sites.all (fun site =>
    match ScalarOp.parse site.instruction.op with
    | some scalar => scalar.valid && !scalar.encode.anyLocked && decide (scalar.encode = site.instruction.op)
    | none => false) = true := by
  decide +kernel

set_option maxRecDepth 65536 in
theorem linked_scalar {site : Site} (known : site ∈ sites) :
    ∃ scalar : ScalarOp, scalar.valid = true ∧ scalar.encode.anyLocked = false ∧ scalar.encode = site.instruction.op := by
  have checked := List.all_eq_true.mp linked_scalar_profile site known
  cases parsed : ScalarOp.parse site.instruction.op with
  | none => rw [parsed] at checked; contradiction
  | some scalar =>
    rw [parsed] at checked
    obtain ⟨flags, same⟩ := Bool.and_eq_true_iff.mp checked
    obtain ⟨valid, unlock⟩ := Bool.and_eq_true_iff.mp flags
    exact ⟨scalar, valid, (by simpa using unlock), of_decide_eq_true same⟩

structure ScalarObservation where
  regs : Regs
  mem : Mem
  pc : Val
  changedCondition : Option (Bool × Bool)

def observedState (withFlags : Bool) (s : Cpu) : ScalarObservation :=
  ⟨s.regs, s.mem, s.rip, if withFlags then some (s.flags.cf, s.flags.zf) else none⟩

def registerOutput (size : Size) (dst : GPR) (value next : Val) (s : Cpu) : ScalarObservation :=
  ⟨s.regs.set dst (Value.writeView size (s.regs.get dst) value), s.mem, next, none⟩

def noPublicUpdate (next : Val) (s : Cpu) : ScalarObservation :=
  ⟨s.regs, s.mem, next, none⟩

def shiftAmount (state : Cpu) : ShiftAmt → BitVec 8
  | .imm8 count => count
  | .cl => (state.getReg .b .rcx).setWidth 8

def ScalarOp.project (op : ScalarOp) (len : Nat) (s : Cpu) : ScalarObservation :=
  let next := s.rip + BitVec.ofNat 64 len
  match op with
  | .move size dst src => registerOutput size dst (s.readOperand size next src) next s
  | .store size dst src => ⟨s.regs, s.mem.writeSize size (dst.addr s next) (s.readOperand size next src), next, none⟩
  | .extend ds ss dst src => registerOutput ds dst (Value.zext ss (s.readOperand ss next src)) next s
  | .add size dst src => registerOutput size dst (Flags.addResult size (s.getReg size dst) (s.readOperand size next src)) next s
  | .sub size dst src => registerOutput size dst (Flags.subResult size (s.getReg size dst) (s.readOperand size next src)) next s
  | .bitOr size dst src => registerOutput size dst (Value.trunc size (s.getReg size dst ||| s.readOperand size next src)) next s
  | .zero dst => registerOutput .d dst 0 next s
  | .compare size lhs rhs =>
    let flags := Flags.sub size (s.readOperand size next lhs) (s.readOperand size next rhs) default
    ⟨s.regs, s.mem, next, some (flags.cf, flags.zf)⟩
  | .test size lhs rhs =>
    let flags := Flags.logic size (Value.trunc size (s.getReg size lhs &&& s.getReg size rhs)) false default
    ⟨s.regs, s.mem, next, some (flags.cf, flags.zf)⟩
  | .inc size dst => registerOutput size dst (Flags.addResult size (s.getReg size dst) 1) next s
  | .dec size dst => registerOutput size dst (Flags.subResult size (s.getReg size dst) 1) next s
  | .shift left size dst amt =>
    let count := Flags.shiftCount size (shiftAmount s amt)
    let v := s.getReg size dst
    registerOutput size dst (if left then Value.trunc size (v <<< count) else Value.trunc size v >>> count) next s
  | .address size dst ea => registerOutput size dst (ea.offset s next) next s
  | .imul size dst src value =>
    let v := Value.imulPair size (s.getReg size src) (Value.trunc size value)
    registerOutput size dst v.1 next s
  | .save reg =>
    let stack := s.regs.rsp - 8#64
    ⟨s.regs.set .rsp stack, s.mem.writeSize .q stack (s.regs.get reg), next, none⟩
  | .restore reg =>
    let stack := s.regs.rsp
    ⟨(s.regs.set .rsp (stack + 8#64)).set reg (s.mem.readSize .q stack), s.mem, next, none⟩
  | .jump d => noPublicUpdate (if canonical (next + d) then next + d else s.rip) s
  | .branch cc d => noPublicUpdate (if cc.eval s.flags then
      if canonical (next + d) then next + d else s.rip else next) s
  | .ret =>
    let link := s.mem.readSize .q s.regs.rsp
    if canonical link then registerOutput .q .rsp (s.regs.rsp + 8#64) link s else noPublicUpdate s.rip s

set_option maxRecDepth 32768 in
set_option maxHeartbeats 12000000 in
set_option linter.unusedSimpArgs false in
theorem ScalarOp.project_matches (op : ScalarOp) (len : Nat) (s : Cpu)
    (valid : op.valid = true) (unlocked : op.encode.anyLocked = false) (alive : s.ms = none) :
    observedState (definesCondition op.encode) (step ⟨op.encode, len⟩ s) = op.project len s := by
  have unlockedInstr : op.encode.lockIllegal = false := by
    unfold Op.lockIllegal
    rw [unlocked]
    rfl
  simp only [step, Cpu.stopped, alive, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, unlockedInstr]
  cases op with
  | move size dst src =>
    simp [ScalarOp.encode, alive, wellFormed2, Operand.isMem,
      observedState, definesCondition, ScalarOp.project, Cpu.writeOperand, Cpu.setReg, Cpu.setRip, registerOutput]
  | store size ea src =>
    have notMemory : src.isMem = false := by
      have present := (Bool.and_eq_true_iff.mp valid).2
      simpa using present
    simp [ScalarOp.encode, alive, wellFormed2, notMemory, observedState, definesCondition, ScalarOp.project, Cpu.writeOperand, Cpu.writeMem, Cpu.setRip]
  | extend ds ss dst src =>
    simp [ScalarOp.encode, alive, observedState, definesCondition,
      ScalarOp.project, Cpu.setReg, Cpu.setRip, registerOutput]
  | add size dst src | sub size dst src =>
    simp [ScalarOp.encode, alive, wellFormed2, Operand.isMem,
      observedState, definesCondition, ScalarOp.project, Cpu.writeOperand, Cpu.readOperand,
      Cpu.setReg, Cpu.setRip, Cpu.setFlags, registerOutput]
  | bitOr size dst src | zero dst =>
    simp [ScalarOp.encode, alive, wellFormed2, Operand.isMem,
      observedState, definesCondition, ScalarOp.project, Cpu.writeOperand, Cpu.readOperand, Cpu.getReg,
      Cpu.setReg, Cpu.setRip, Cpu.setFlags, Cpu.undefBit, registerOutput, Value.trunc]
  | compare size lhs rhs =>
    have operands := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp valid).1).1
    simp [ScalarOp.encode, alive, operands, observedState,
      definesCondition, ScalarOp.project, Cpu.setRip, Cpu.setFlags, Flags.sub, Flags.fromResult]
  | test size lhs rhs =>
    simp [ScalarOp.encode, alive, wellFormed2, Operand.isMem,
      observedState, definesCondition, ScalarOp.project, Cpu.readOperand, Cpu.setRip, Cpu.setFlags,
      Cpu.undefBit, Flags.logic, Flags.fromResult]
  | inc size dst | dec size dst =>
    simp [ScalarOp.encode, alive, observedState, definesCondition,
      ScalarOp.project, Cpu.writeOperand, Cpu.readOperand, Cpu.setReg, Cpu.setRip, Cpu.setFlags, registerOutput]
  | shift left size dst amt =>
    cases left <;> cases amt <;>
      simp [ScalarOp.encode, alive, observedState, definesCondition,
        ScalarOp.project, Cpu.writeOperand, Cpu.readOperand, Cpu.setReg, Cpu.setRip, Cpu.setFlags,
        Cpu.undefBit, registerOutput, shiftAmount] <;>
      split <;> simp
  | address size dst ea =>
    simp [ScalarOp.encode, alive, observedState, definesCondition,
      ScalarOp.project, Cpu.setReg, Cpu.setRip, registerOutput]
  | imul size dst src value =>
    have supported : imulrEncodable size = true := valid
    simp [ScalarOp.encode, alive, observedState, definesCondition,
      ScalarOp.project, supported, Cpu.readOperand, Cpu.setReg, Cpu.setRip, Cpu.setFlags,
      Cpu.undefBit, registerOutput]
  | save reg =>
    simp [ScalarOp.encode, alive, observedState, definesCondition,
      ScalarOp.project, Cpu.readOperand, Cpu.getReg, Cpu.push, Cpu.writeMem, Cpu.setReg, Cpu.setRip,
      Regs.get, Value.writeView, Value.trunc_q]
  | restore reg =>
    simp [ScalarOp.encode, alive, observedState, definesCondition,
      ScalarOp.project, Cpu.writeOperand, Cpu.popValue, Cpu.readMem, Cpu.setReg, Cpu.setRip,
      Regs.get, Value.writeView, Value.trunc_q]
  | jump displacement =>
    simp [ScalarOp.encode, alive, observedState, definesCondition,
      ScalarOp.project, noPublicUpdate, Cpu.setRipChecked, Cpu.halt] <;>
      split <;> simp
  | branch cc displacement =>
    by_cases taken : cc.eval s.flags = true <;>
      by_cases target : canonical (s.rip + BitVec.ofNat 64 len + displacement) = true <;>
      simp [ScalarOp.encode, alive, observedState, definesCondition, taken, target,
        ScalarOp.project, noPublicUpdate, Cpu.setRip, Cpu.setRipChecked, Cpu.halt]
  | ret =>
    simp [ScalarOp.encode, alive, observedState, definesCondition,
      ScalarOp.project, registerOutput, noPublicUpdate, Cpu.setReg, Cpu.readMem, Cpu.halt, Regs.get] <;>
      split <;> simp

end Snappy.CompressBlock.X86_64

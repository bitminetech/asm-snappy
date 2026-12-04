import SnappyProofs.UncompressBlock.X86_64PublicLiveSimple

namespace Snappy.UncompressBlock.X86_64

open X86

private def logicResult (kind : BinKind) (width : Size) (a b : Val) : Val :=
  Value.trunc width (match kind with
    | .and | .test => a &&& b
    | .or => a ||| b
    | _ => a ^^^ b)

private def binaryValues (kind : BinKind) (width : Size) (a b : Val) : Val :=
  match kind with
  | .add => Flags.addResult width a b
  | .sub | .cmp => Flags.subResult width a b
  | _ => logicResult kind width a b

private def binaryWrites : BinKind → Bool
  | .cmp | .test => false
  | _ => true

private def arithmeticEnvironment (kind : BinKind) (width : Size) (a b : Val) (s : Cpu) : Cpu :=
  match kind with
  | .add => s.setFlags (Flags.add width a b s.flags)
  | .sub | .cmp => s.setFlags (Flags.sub width a b s.flags)
  | _ => s.undefBit.2.setFlags
      (Flags.logic width (binaryValues kind width a b) s.undefBit.1 s.flags)

private theorem binaryStaticWrites (kind : BinKind) (width : Size) (dest src : Operand) (len : Nat) :
    staticSet ⟨.bin kind width dest src, len⟩ =
      .carry :: .zero :: if binaryWrites kind then destinationSet width dest else [] := by
  cases kind <;> rfl

private theorem alignedBinaryFlags {kind : BinKind} {width : Size} {a₁ a₂ b₁ b₂ : Val}
    {left right : Cpu} (sameValue : binaryValues kind width a₁ b₁ = binaryValues kind width a₂ b₂)
    (sameInputs : kind = .add ∨ kind = .sub ∨ kind = .cmp → a₁ = a₂ ∧ b₁ = b₂) :
    let first := arithmeticEnvironment kind width a₁ b₁ left
    let second := arithmeticEnvironment kind width a₂ b₂ right
    first.flags.cf = second.flags.cf ∧ first.flags.zf = second.flags.zf := by
  cases kind <;> simp only [arithmeticEnvironment, Cpu.setFlags]
  case add =>
    obtain ⟨a, b⟩ := sameInputs (.inl rfl)
    simp only [Flags.add, Flags.fromResult, a, b, and_self]
  case sub =>
    obtain ⟨a, b⟩ := sameInputs (.inr (.inl rfl))
    simp only [Flags.sub, Flags.fromResult, a, b, and_self]
  case cmp =>
    obtain ⟨a, b⟩ := sameInputs (.inr (.inr rfl))
    simp only [Flags.sub, Flags.fromResult, a, b, and_self]
  all_goals simp [Flags.logic, Flags.fromResult, sameValue]

set_option linter.unusedSimpArgs false in
private theorem modelBinary {state : Cpu} {kind : BinKind} {width : Size} {dest : GPR} {high : Bool}
    {src : Operand} {len : Nat}
    (supported : scalarLiveSupported ⟨.bin kind width (.reg dest high) src, len⟩ = true)
    (live : state.ms = none) :
    let next := state.rip + BitVec.ofNat 64 len
    let a := state.readOperand width next (.reg dest high)
    let b := state.readOperand width next src
    let flags := arithmeticEnvironment kind width a b state
    step ⟨.bin kind width (.reg dest high) src, len⟩ state =
      (if binaryWrites kind then flags.setReg width dest (binaryValues kind width a b) high else flags).setRip next := by
  cases src <;> cases kind <;> try contradiction
  all_goals simp [step, Cpu.stopped, live, Op.lockIllegal, Op.anyLocked, Op.eas, wellFormed2, Operand.isMem,
    binaryWrites, arithmeticEnvironment, binaryValues, logicResult, Cpu.writeOperand, Cpu.undefBit]

theorem binaryTransfer {left right : Cpu} {wanted : List LiveField}
    {kind : BinKind} {width : Size} {dest : GPR} {high : Bool} {src : Operand} {len : Nat}
    (ips : left.rip = right.rip) (memory : left.mem = right.mem)
    (running₁ : left.ms = none) (running₂ : right.ms = none)
    (ordinary : scalarLiveSupported ⟨.bin kind width (.reg dest high) src, len⟩ = true)
    (transfer : TransferAgreement ⟨.bin kind width (.reg dest high) src, len⟩ wanted left right) :
    Synchronized wanted (step ⟨.bin kind width (.reg dest high) src, len⟩ left)
      (step ⟨.bin kind width (.reg dest high) src, len⟩ right) := by
  let op := Operand.reg dest high
  let target := right.rip + BitVec.ofNat 64 len
  let a₁ := left.readOperand width target op
  let a₂ := right.readOperand width target op
  let b₁ := left.readOperand width target src
  let b₂ := right.readOperand width target src
  have needed (noShortcut : binZeroSelf kind width op src = false) : a₁ = a₂ ∧ b₁ = b₂ := by
    have used := transfer.1
    change ValuesAgree (if binZeroSelf kind width op src then [] else operandUsed op ++ operandUsed src) left right at used
    rw [noShortcut] at used
    simp only [Bool.false_eq_true, ite_false] at used
    have srcOrdinary : segmentFree src = true := by
      cases src <;> first | rfl | contradiction
    exact ⟨liveOperand (used.restrict (fun _ found => List.mem_append_left _ found)) rfl memory rfl,
      liveOperand (used.restrict (fun _ found => List.mem_append_right _ found)) rfl memory srcOrdinary⟩
  have inputAgreement : kind = .add ∨ kind = .sub ∨ kind = .cmp → a₁ = a₂ ∧ b₁ = b₂ := by
    rintro (rfl | rfl | rfl) <;> exact needed rfl
  have sameValue : binaryValues kind width a₁ b₁ = binaryValues kind width a₂ b₂ := by
    cases zero : binZeroSelf kind width op src
    · obtain ⟨a, b⟩ := needed zero
      rw [a, b]
    · have tests := Bool.and_eq_true_iff.mp zero
      have equals : op = src := of_decide_eq_true tests.2
      have xor : kind = .xor := of_decide_eq_true (Bool.and_eq_true_iff.mp tests.1).1
      simp [xor, binaryValues, logicResult, a₁, a₂, b₁, b₂, equals]
  let first := arithmeticEnvironment kind width a₁ b₁ left
  let second := arithmeticEnvironment kind width a₂ b₂ right
  have flags := alignedBinaryFlags (left := left) (right := right) sameValue inputAgreement
  have general (killed : List LiveField) (specified : staticSet ⟨.bin kind width op src, len⟩ = .carry :: .zero :: killed) :
      ExistingAgreement first second wanted killed := by
    intro f member outside
    cases f with
    | reg r =>
      have original := transfer.2 (.reg r) member (by rw [specified]; simp [outside])
      change left.regs.get r = right.regs.get r at original
      cases kind <;> exact original
    | carry =>
      change (if first.flags.cf then 1 else 0) = _
      rw [flags.1]
      rfl
    | zero =>
      change (if first.flags.zf then 1 else 0) = _
      rw [flags.2]
      rfl
  have firstRip : first.rip = left.rip := by cases kind <;> rfl
  have secondRip : second.rip = right.rip := by cases kind <;> rfl
  have firstLive : first.ms = left.ms := by cases kind <;> rfl
  have secondLive : second.ms = right.ms := by cases kind <;> rfl
  have firstMem : first.mem = left.mem := by cases kind <;> rfl
  have secondMem : second.mem = right.mem := by cases kind <;> rfl
  have ipAfter := firstRip.trans (ips.trans secondRip.symm)
  have msAfter := firstLive.trans (running₁.trans (running₂.symm.trans secondLive.symm))
  have memAfter := firstMem.trans (memory.trans secondMem.symm)
  have moving : left.rip + BitVec.ofNat 64 len = target := congrArg (fun pc => pc + BitVec.ofNat 64 len) ips
  rw [modelBinary ordinary running₁, modelBinary ordinary running₂, moving]
  change Synchronized wanted
    ((if binaryWrites kind then first.setReg width dest (binaryValues kind width a₁ b₁) high else first).setRip target)
    ((if binaryWrites kind then second.setReg width dest (binaryValues kind width a₂ b₂) high else second).setRip target)
  rw [sameValue]
  cases writes : binaryWrites kind
  · have retained : ExistingAgreement first second wanted [] := by
      apply general
      rw [binaryStaticWrites, writes]
      rfl
    exact (show Synchronized wanted first second from ⟨⟨ipAfter, msAfter, existingOfNoKills retained⟩, memAfter⟩).advance
  · have retained : ExistingAgreement first second wanted (destinationSet width op) := by
      apply general
      rw [binaryStaticWrites, writes]
      rfl
    have saved : Synchronized wanted (first.setReg width dest (binaryValues kind width a₂ b₂) high)
        (second.setReg width dest (binaryValues kind width a₂ b₂) high) :=
      ⟨⟨ipAfter, msAfter, writeRegisterFields retained⟩, memAfter⟩
    exact saved.advance

end Snappy.UncompressBlock.X86_64

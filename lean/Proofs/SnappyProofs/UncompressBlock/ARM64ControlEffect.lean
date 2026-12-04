import SnappyProofs.UncompressBlock.ARM64ControlState
import SnappyProofs.UncompressBlock.ARM64ReplayRelation

namespace Snappy.UncompressBlock.ARM64

open Arm64

/-- Span words, tags and metadata form the public feed. The four payload
loads are omitted, and no address, store value, or branch enters the feed. -/
def publicWords (site : Nat) (state : State) : Instr → List Address
  | .ldr _ size signed _ address =>
    if payloadLoad site then [] else [state.mem.readSized size signed (evalAddrMode state address).1]
  | .ldp width signed _ _ address =>
    let size := pairSize width signed
    let effective := (evalAddrMode state address).1
    [state.mem.readSized size signed effective,
      state.mem.readSized size signed (effective + BitVec.ofNat 64 size.bytes)]
  | _ => []

structure AgreesAfter (left right nextLeft nextRight : State) (written : List Reg)
    (privateDest : Option Reg) : Prop where
  pc : nextLeft.pc = nextRight.pc
  flags : nextLeft.pstate = nextRight.pstate
  read : ∀ register, privateDest ≠ some register →
    (register ∉ written → left.readReg64 register = right.readReg64 register) →
    nextLeft.readReg64 register = nextRight.readReg64 register

private def installFlags (state : State) : Option PState → State
  | none => state
  | some flags => state.setPState flags

private def writeComputed (state : State) (width : Width) (dst : Reg) (value : Address) (flags : Option PState) :=
  (installFlags (state.writeReg width dst value) flags).advancePC

private theorem agreed_condition (left right : State) (targetLeft targetRight : Address)
    (control : left.pc = right.pc) (flags : left.pstate = right.pstate)
    (target : targetLeft = targetRight) (taken : Bool) :
    AgreesAfter left right
      (if taken then left.setPC targetLeft else left.advancePC)
      (if taken then right.setPC targetRight else right.advancePC) [] none := by
  cases taken
  · exact ⟨congrArg (· + 4#64) control, flags, fun register _ old => by
      cases register <;> exact old (by simp)⟩
  · exact ⟨target, flags, fun register _ old => by cases register <;> exact old (by simp)⟩

private theorem computed_agrees (left right : State) (width : Width) (dst : Reg)
    (value : Address) (flags : Option PState)
    (samePC : left.pc = right.pc) (sameFlags : left.pstate = right.pstate) :
    AgreesAfter left right (writeComputed left width dst value flags)
      (writeComputed right width dst value flags) [dst] none := by
  refine ⟨?_, ?_, ?_⟩
  · cases flags <;> exact congrArg (· + 4#64) samePC
  · cases flags
    · exact sameFlags
    · rfl
  · intro register _ old
    have same := operand_write_agrees (left := left) (right := right)
      (register := register) (written := dst) (leftValue := value) (rightValue := value) width
      (fun _ => rfl) (fun neq => old (by simpa using neq))
    cases flags <;> cases register <;> exact same

private def applyWriteback (state : State) : Option (Reg × Address) → State
  | none => state
  | some (dst, value) => state.writeReg64 dst value

private theorem writeback_agrees {left right : State} {register : Reg} {addr : AddrMode}
    {writeback : Option (Reg × Address)} (found : (evalAddrMode left addr).2 = writeback)
    (old : register ∉ writebackReg addr → left.readReg64 register = right.readReg64 register) :
    (applyWriteback left writeback).readReg64 register = (applyWriteback right writeback).readReg64 register := by
  rcases writeback with _ | ⟨dst, value⟩
  · apply old
    cases addr <;> simp [evalAddrMode, writebackReg] at found ⊢
  · apply write_reg_agrees (fun _ => rfl)
    intro notDest
    apply old
    intro overwritten
    cases addr <;> simp [evalAddrMode, writebackReg] at found overwritten
    all_goals exact notDest (overwritten.trans found.1)

private theorem stored_pc (state : State) (writeback : Option (Reg × Address)) :
    (applyWriteback state writeback).advancePC.pc = state.pc + 4 := by
  rcases writeback with _ | ⟨reg, value⟩ <;> rfl

private theorem stored_flags (state : State) (writeback : Option (Reg × Address)) :
    (applyWriteback state writeback).advancePC.pstate = state.pstate := by
  rcases writeback with _ | ⟨reg, value⟩ <;> rfl

private theorem writeback_pc (state : State) (writeback : Option (Reg × Address)) :
    (applyWriteback state writeback).pc = state.pc := by
  rcases writeback with _ | ⟨reg, value⟩ <;> rfl

private theorem writeback_flags (state : State) (writeback : Option (Reg × Address)) :
    (applyWriteback state writeback).pstate = state.pstate := by
  rcases writeback with _ | ⟨reg, value⟩ <;> rfl

private theorem loaded_agrees {left right : State} {site : Nat} (same : SameControl site left right)
    (width : Width) (dst : Reg) (addr : AddrMode) (writeback : Option (Reg × Address))
    (found : (evalAddrMode left addr).2 = writeback) (leftValue rightValue : Address)
    (privateDest : Option Reg) (known : privateDest ≠ some dst → leftValue = rightValue) :
    AgreesAfter left right
      ((applyWriteback left writeback).writeReg width dst leftValue).advancePC
      ((applyWriteback right writeback).writeReg width dst rightValue).advancePC
      (dst :: writebackReg addr) privateDest := by
  refine ⟨?_, ?_, ?_⟩
  · change (applyWriteback left writeback).pc + 4 = (applyWriteback right writeback).pc + 4
    rw [writeback_pc, writeback_pc, same.pc]
  · change (applyWriteback left writeback).pstate = (applyWriteback right writeback).pstate
    rw [writeback_flags, writeback_flags, same.flags]
  · intro reg exposed old
    have agree := operand_write_agrees (left := applyWriteback left writeback)
      (right := applyWriteback right writeback) (register := reg) (written := dst)
      (leftValue := leftValue) (rightValue := rightValue) width (fun equal => known (equal ▸ exposed))
      (fun other => writeback_agrees found (fun stable => old (by simp [other, stable])))
    cases reg <;> exact agree

private theorem store_agrees {left right : State} {site : Nat} (same : SameControl site left right)
    (addr : AddrMode) (writeback : Option (Reg × Address)) (found : (evalAddrMode left addr).2 = writeback)
    (leftMemory rightMemory : Memory) :
    AgreesAfter left right (applyWriteback (left.setMem leftMemory) writeback).advancePC
      (applyWriteback (right.setMem rightMemory) writeback).advancePC (writebackReg addr) none := by
  refine ⟨?_, ?_, ?_⟩
  · rw [stored_pc, stored_pc]
    exact congrArg (· + 4#64) same.pc
  · rw [stored_flags, stored_flags]
    exact same.flags
  · intro register _ old
    have stateAgrees := writeback_agrees (left := left) (right := right) (register := register) found old
    rcases writeback with _ | ⟨dst, value⟩
    · cases register <;> exact stateAgrees
    · cases register <;> exact stateAgrees

private theorem pair_agrees {left right : State} {site : Nat} (same : SameControl site left right)
    (width : Width) (first second : Reg) (addr : AddrMode) (writeback : Option (Reg × Address))
    (found : (evalAddrMode left addr).2 = writeback) (firstValue secondValue : Address) :
    AgreesAfter left right (pairFinish left writeback width first second firstValue secondValue)
      (pairFinish right writeback width first second firstValue secondValue)
      (first :: second :: writebackReg addr) none := by
  refine ⟨?_, ?_, ?_⟩
  · rcases writeback with _ | ⟨register, position⟩ <;> exact congrArg (· + 4#64) same.pc
  · rcases writeback with _ | ⟨register, position⟩ <;> exact same.flags
  · intro register _ old
    have readOld (notFirst : register ≠ first) (notSecond : register ≠ second) :
        (applyWriteback left writeback).readReg64 register = (applyWriteback right writeback).readReg64 register :=
      writeback_agrees found (fun unchanged => old (by simp [notFirst, notSecond, unchanged]))
    have readNew := operand_write_agrees
      (left := (applyWriteback left writeback).writeReg width first firstValue)
      (right := (applyWriteback right writeback).writeReg width first firstValue)
      (register := register) (written := second) (leftValue := secondValue) (rightValue := secondValue)
      width (fun _ => rfl) (fun notSecond => operand_write_agrees width (fun _ => rfl) (fun notFirst => readOld notFirst notSecond))
    rcases writeback with _ | ⟨out, updated⟩ <;> cases register <;> exact readNew

set_option linter.unusedSimpArgs false in
private theorem load_effect {base : Address} {site : Nat} {left right : State}
    (same : SameControl site left right) (width : Width) (size : MemWidth) (signed : Bool)
    (dst : Reg) (addr : AddrMode) (inputs : RegistersAgree left right (addressRegs addr))
    (leftOK : ((program base).evalInst (.ldr width size signed dst addr) left).status = .Running)
    (rightOK : ((program base).evalInst (.ldr width size signed dst addr) right).status = .Running)
    (words : publicWords site left (.ldr width size signed dst addr) =
      publicWords site right (.ldr width size signed dst addr)) :
    AgreesAfter left right ((program base).evalInst (.ldr width size signed dst addr) left)
      ((program base).evalInst (.ldr width size signed dst addr) right)
      (writesReg (.ldr width size signed dst addr)) (payloadDest site (.ldr width size signed dst addr)) := by
  have addrEq := address_values left right addr inputs
  have readLeft := surviving_load width size signed dst addr leftOK
  have readRight := surviving_load width size signed dst addr rightOK
  have alignedLeft : checkAddrSPAligned left addr = true := by
    cases h : checkAddrSPAligned left addr
    · simp [Program.evalInst, execInstWithSvc, State.setStatus, h] at leftOK
    · rfl
  have alignedRight : checkAddrSPAligned right addr = true := by
    cases h : checkAddrSPAligned right addr
    · simp [Program.evalInst, execInstWithSvc, State.setStatus, h] at rightOK
    · rfl
  let leftValue := left.mem.readSized size signed (evalAddrMode left addr).1
  let rightValue := right.mem.readSized size signed (evalAddrMode right addr).1
  let secret := payloadDest site (.ldr width size signed dst addr)
  have valueEq : secret ≠ some dst → leftValue = rightValue := by
    intro exposed
    by_cases hidden : payloadLoad site = true
    · exact (exposed (by simp [secret, payloadDest, hidden])).elim
    · have known : [leftValue] = [rightValue] := by
        simpa [publicWords, hidden, leftValue, rightValue] using words
      exact List.cons.inj known |>.1
  have proof := loaded_agrees same width dst addr (evalAddrMode left addr).2 rfl leftValue rightValue secret valueEq
  rw [← addrEq] at readRight
  rcases writeback : (evalAddrMode left addr).2 with _ | ⟨reg, updated⟩ <;>
    simpa [Program.evalInst, execInstWithSvc, alignedLeft, alignedRight, ← addrEq, readLeft, readRight,
      leftValue, rightValue, applyWriteback, writesReg, writeback] using proof

set_option linter.unusedSimpArgs false in
private theorem store_effect {base : Address} {site : Nat} {left right : State}
    (same : SameControl site left right) (size : MemWidth) (src : Reg) (addr : AddrMode)
    (inputs : RegistersAgree left right (addressRegs addr))
    (leftOK : ((program base).evalInst (.str size src addr) left).status = .Running)
    (rightOK : ((program base).evalInst (.str size src addr) right).status = .Running) :
    AgreesAfter left right ((program base).evalInst (.str size src addr) left)
      ((program base).evalInst (.str size src addr) right)
      (writesReg (.str size src addr)) (payloadDest site (.str size src addr)) := by
  have addrEq := address_values left right addr inputs
  have writeLeft := surviving_store size src addr leftOK
  have writeRight := surviving_store size src addr rightOK
  have alignedLeft : checkAddrSPAligned left addr = true := by
    cases h : checkAddrSPAligned left addr
    · simp [Program.evalInst, execInstWithSvc, State.setStatus, h] at leftOK
    · rfl
  have alignedRight : checkAddrSPAligned right addr = true := by
    cases h : checkAddrSPAligned right addr
    · simp [Program.evalInst, execInstWithSvc, State.setStatus, h] at rightOK
    · rfl
  let leftMem := left.mem.writeSized size (evalAddrMode left addr).1 (left.readReg64 src)
  let rightMem := right.mem.writeSized size (evalAddrMode right addr).1 (right.readReg64 src)
  have proof := store_agrees same addr (evalAddrMode left addr).2 rfl leftMem rightMem
  rw [← addrEq] at writeRight
  rcases writeback : (evalAddrMode left addr).2 with _ | ⟨reg, updated⟩ <;>
    simpa [Program.evalInst, execInstWithSvc, alignedLeft, alignedRight, ← addrEq, writeLeft, writeRight,
      leftMem, rightMem, applyWriteback, writesReg, payloadDest, writeback] using proof

private theorem pair_effect {base : Address} {site : Nat} {left right : State}
    (same : SameControl site left right) (width : Width) (signed : Bool)
    (first second : Reg) (addr : AddrMode) (inputs : RegistersAgree left right (addressRegs addr))
    (leftOK : ((program base).evalInst (.ldp width signed first second addr) left).status = .Running)
    (rightOK : ((program base).evalInst (.ldp width signed first second addr) right).status = .Running)
    (words : publicWords site left (.ldp width signed first second addr) =
      publicWords site right (.ldp width signed first second addr)) :
    AgreesAfter left right ((program base).evalInst (.ldp width signed first second addr) left)
      ((program base).evalInst (.ldp width signed first second addr) right)
      (writesReg (.ldp width signed first second addr)) (payloadDest site (.ldp width signed first second addr)) := by
  let size := pairSize width signed
  let ea := (evalAddrMode left addr).1
  let writeback := (evalAddrMode left addr).2
  have equalAddress := address_values left right addr inputs
  have addrLeft : evalAddrMode left addr = (ea, writeback) := rfl
  have addrRight : evalAddrMode right addr = (ea, writeback) := equalAddress.symm
  have leftReads := surviving_pair width signed first second addr leftOK
  have rightReads := surviving_pair width signed first second addr rightOK
  rw [← pair_size] at leftReads rightReads
  have alignLeft : checkAddrSPAligned left addr = true := by
    cases h : checkAddrSPAligned left addr
    · simp [Program.evalInst, execInstWithSvc, State.setStatus, h] at leftOK
    · rfl
  have alignRight : checkAddrSPAligned right addr = true := by
    cases h : checkAddrSPAligned right addr
    · simp [Program.evalInst, execInstWithSvc, State.setStatus, h] at rightOK
    · rfl
  have readRight : right.mem.canRead ea size.bytes = true ∧
      right.mem.canRead (ea + BitVec.ofNat 64 size.bytes) size.bytes = true := by
    simpa only [addrRight] using rightReads
  let firstLeft := left.mem.readSized size signed ea
  let firstRight := right.mem.readSized size signed ea
  let secondLeft := left.mem.readSized size signed (ea + BitVec.ofNat 64 size.bytes)
  let secondRight := right.mem.readSized size signed (ea + BitVec.ofNat 64 size.bytes)
  have values : [firstLeft, secondLeft] = [firstRight, secondRight] := by
    simpa only [publicWords, addrLeft, addrRight] using words
  have eqFirst := (List.cons.inj values).1
  have eqSecond := (List.cons.inj (List.cons.inj values).2).1
  rw [pair_evaluates base left width signed first second addr alignLeft ea writeback addrLeft leftReads.1 leftReads.2,
    pair_evaluates base right width signed first second addr alignRight ea writeback addrRight readRight.1 readRight.2]
  change AgreesAfter left right (pairFinish left writeback (pairWidth width signed) first second firstLeft secondLeft)
    (pairFinish right writeback (pairWidth width signed) first second firstRight secondRight) _ _
  rw [eqFirst, eqSecond]
  simpa [writesReg, payloadDest] using pair_agrees same (pairWidth width signed) first second addr writeback rfl firstRight secondRight

set_option maxRecDepth 32768 in
set_option linter.unusedSimpArgs false in
theorem equal_control_effect {base : Address} {site : Nat} {left right : State} {instruction : Instr}
    (inside : site < 95) (decodedAt : decoded site = some instruction)
    (same : SameControl site left right)
    (leftOK : ((program base).evalInst instruction left).status = .Running)
    (rightOK : ((program base).evalInst instruction right).status = .Running)
    (words : publicWords site left instruction = publicWords site right instruction) :
    AgreesAfter left right ((program base).evalInst instruction left) ((program base).evalInst instruction right)
      (writesReg instruction) (payloadDest site instruction) := by
  have classification := permitted_image ⟨site, inside⟩
  have allowed : permitted instruction = true := by simpa [decodedAt] using classification
  have inputs := same.inputs inside decodedAt
  cases local_instruction_of_permitted allowed
  case ldr w size signed dst addr => exact load_effect same w size signed dst addr inputs leftOK rightOK words
  case str size src addr => exact store_effect same size src addr inputs leftOK rightOK
  case ldp w signed first second addr => exact pair_effect same w signed first second addr inputs leftOK rightOK words
  case b offset =>
    simpa [Program.evalInst, execInstWithSvc, writesReg, payloadDest] using
      agreed_condition left right (left.pc + offset) (right.pc + offset) same.pc same.flags
        (congrArg (· + offset) same.pc) true
  case ret register =>
    have address := inputs register (by simp [controlInputs])
    simpa [Program.evalInst, execInstWithSvc, writesReg, payloadDest] using
      agreed_condition left right (left.readReg64 register) (right.readReg64 register) same.pc same.flags address true
  case bCond condition offset =>
    simp only [Program.evalInst, execInstWithSvc, same.flags, writesReg, payloadDest, ite_self]
    exact agreed_condition left right (left.pc + offset) (right.pc + offset) same.pc same.flags
      (congrArg (· + offset) same.pc) (ConditionHolds condition right.pstate)
  case cbz width nonzero register offset =>
    have data := read_width_eq (inputs register (by simp [controlInputs])) width
    simp only [Program.evalInst, execInstWithSvc, data, writesReg, payloadDest, ite_self]
    exact agreed_condition left right (left.pc + offset) (right.pc + offset) same.pc same.flags
      (congrArg (· + offset) same.pc)
      (if nonzero then (right.readReg width register == 0#64) != true else right.readReg width register == 0#64)
  case addSubImm width op dst source imm shift =>
    have sourceEq := read_width_eq (inputs source (by simp [controlInputs])) width
    simp only [Program.evalInst, execInstWithSvc, execAddSubImm, sourceEq, writesReg, payloadDest, ite_self]
    rcases evalAddSub width op (right.readReg width source)
      (if shift then imm.zeroExtend 64 <<< 12 else imm.zeroExtend 64) none with ⟨value, flags⟩
    cases flags with
    | none => exact computed_agrees left right width dst value none same.pc same.flags
    | some bits => exact computed_agrees left right width dst value (some bits) same.pc same.flags
  case addSubShift width op dst lhs rhs shift amount =>
    have lhsEq := read_width_eq (inputs lhs (by simp [controlInputs])) width
    have rhsEq := read_width_eq (inputs rhs (by simp [controlInputs])) width
    simp only [Program.evalInst, execInstWithSvc, execAddSubShift, lhsEq, rhsEq, writesReg, payloadDest, ite_self]
    rcases evalAddSub width op (right.readReg width lhs)
      (shiftVal width (right.readReg width rhs) shift amount) none with ⟨value, flags⟩
    cases flags with
    | none => exact computed_agrees left right width dst value none same.pc same.flags
    | some bits => exact computed_agrees left right width dst value (some bits) same.pc same.flags
  case logicalImm width op dst source mask =>
    have sourceEq := read_width_eq (inputs source (by simp [controlInputs])) width
    simp only [Program.evalInst, execInstWithSvc, execLogicalImm, sourceEq, same.flags, writesReg, payloadDest, ite_self]
    rcases evalLogical width op (right.readReg width source) mask right.pstate with ⟨value, flags⟩
    cases flags with
    | none => exact computed_agrees left right width dst value none same.pc same.flags
    | some bits => exact computed_agrees left right width dst value (some bits) same.pc same.flags
  case logicalShift width op dst lhs rhs shift amount =>
    have lhsEq := read_width_eq (inputs lhs (by simp [controlInputs])) width
    have rhsEq := read_width_eq (inputs rhs (by simp [controlInputs])) width
    simp only [Program.evalInst, execInstWithSvc, execLogicalShift, lhsEq, rhsEq, same.flags, writesReg, payloadDest, ite_self]
    rcases evalLogical width op (right.readReg width lhs)
      (shiftVal width (right.readReg width rhs) shift amount) right.pstate with ⟨value, flags⟩
    cases flags with
    | none => exact computed_agrees left right width dst value none same.pc same.flags
    | some bits => exact computed_agrees left right width dst value (some bits) same.pc same.flags
  case bitfield width op dst source rotation mask =>
    cases op
    case BFM =>
      have dstEq := read_width_eq (inputs dst (by simp [controlInputs])) width
      have sourceEq := read_width_eq (inputs source (by simp [controlInputs])) width
      simp only [Program.evalInst, execInstWithSvc, execBitfield, dstEq, sourceEq, writesReg, payloadDest, ite_self]
      exact computed_agrees left right width dst _ none same.pc same.flags
    case SBFM =>
      have sourceEq := read_width_eq (inputs source (by simp [controlInputs])) width
      simp only [Program.evalInst, execInstWithSvc, execBitfield, sourceEq, writesReg, payloadDest, ite_self]
      exact computed_agrees left right width dst
        (evalBitfield width .SBFM 0 (right.readReg width source) rotation mask) none same.pc same.flags
    case UBFM =>
      have sourceEq := read_width_eq (inputs source (by simp [controlInputs])) width
      simp only [Program.evalInst, execInstWithSvc, execBitfield, sourceEq, writesReg, payloadDest, ite_self]
      exact computed_agrees left right width dst
        (evalBitfield width .UBFM 0 (right.readReg width source) rotation mask) none same.pc same.flags
  case dataProc2 width op dst lhs rhs =>
    have lhsEq := read_width_eq (inputs lhs (by simp [controlInputs])) width
    have rhsEq := read_width_eq (inputs rhs (by simp [controlInputs])) width
    simp only [Program.evalInst, execInstWithSvc, execDataProc2, lhsEq, rhsEq, writesReg, payloadDest, ite_self]
    exact computed_agrees left right width dst _ none same.pc same.flags
  case moveWide width op dst immediate amount =>
    cases op
    · simp only [Program.evalInst, execInstWithSvc, execMoveWide, writesReg, payloadDest, ite_self]
      exact computed_agrees left right width dst _ none same.pc same.flags
    · simp only [Program.evalInst, execInstWithSvc, execMoveWide, writesReg, payloadDest, ite_self]
      exact computed_agrees left right width dst _ none same.pc same.flags
    · have dstEq := read_width_eq (inputs dst (by simp [controlInputs])) width
      simp only [Program.evalInst, execInstWithSvc, execMoveWide, dstEq, writesReg, payloadDest, ite_self]
      exact computed_agrees left right width dst _ none same.pc same.flags

end Snappy.UncompressBlock.ARM64

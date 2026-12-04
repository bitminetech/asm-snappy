import SnappyProofs.CompressBlock.ARM64RegAgreement

namespace Snappy.CompressBlock.ARM64

open Arm64

private def writeALU (s : State) (w : Width) (d : Reg) (calculated : Addr × Option PState) : State :=
  let written := s.writeReg w d calculated.1
  (match calculated.2 with | some p => written.setPState p | none => written).advancePC

private def pairWrites (d : Reg) (new : Option PState) : LiveMask :=
  reg d ||| (if new.isSome then flags else 0#33)

theorem RegistersAgree.alu {a b : State} {future : LiveMask}
    (d : Reg) (valid : d ≠ .gpr 31) (w : Width) (result : Addr × Option PState)
    (same : RegistersAgree a b (future &&& (~~~pairWrites d result.2))) :
    RegistersAgree (writeALU a w d result) (writeALU b w d result) future := by
  rcases result with ⟨val, f⟩
  cases f with
  | none =>
    simp only [pairWrites, Option.isSome_none, Bool.false_eq_true, ite_false, BitVec.or_zero] at same
    exact (same.writeWidth d valid w val).advance
  | some p =>
    have narrowed : RegistersAgree a b ((future &&& ~~~flags) &&& (~~~reg d)) := by
      simpa only [pairWrites, Option.isSome_some, ite_true, BitVec.not_or, BitVec.and_assoc,
        BitVec.and_comm (~~~flags) (~~~reg d)] using same
    exact ((narrowed.writeWidth d valid w val).setFlags p).advance

private theorem clobberable_real {r : Reg}
    (valid : clobberable (fun i => decide (i.toNat < 18 ∧ i ≠ 1 ∧ i ≠ 2)) r = true) : r ≠ .gpr 31 := by
  intro eq
  subst r
  simp [clobberable] at valid

private theorem evalLogical_old (w : Width) (op : LogicalOp) (x y : Addr) (a b : PState) :
    evalLogical w op x y a = evalLogical w op x y b := by cases w <;> rfl

private theorem bitfield_dst (w : Width) (op : BitfieldOp) (a b src : Addr) (r s : Nat)
    (h : op ≠ .BFM) : evalBitfield w op a src r s = evalBitfield w op b src r s := by
  cases op <;> try contradiction
  all_goals unfold evalBitfield
  all_goals repeat first | rfl | split

theorem add_imm_live {a b : State} {future : LiveMask} (w : Width) (o : AddSubOp) (d n : Reg)
    (imm : BitVec 12) (shift : Bool)
    (boundary : permitted (.addSubImm w o d n imm shift) = true)
    (same : RegistersAgree a b (registersRead (.addSubImm w o d n imm shift)))
    (kept : RegistersAgree a b (future &&& (~~~registersWritten (.addSubImm w o d n imm shift)))) :
    RegistersAgree (execAddSubImm w o d n imm shift a) (execAddSubImm w o d n imm shift b) future := by
  have eq := same.readWidth w n (Contains.refl _)
  have dvalid : d ≠ .gpr 31 := clobberable_real boundary
  let offset : Addr := if shift then (imm.zeroExtend 64) <<< 12 else imm.zeroExtend 64
  let computed := evalAddSub w o (a.readReg w n) offset none
  have lhs : execAddSubImm w o d n imm shift a = writeALU a w d computed := rfl
  have rhs : execAddSubImm w o d n imm shift b = writeALU b w d computed := by
    unfold computed
    rw [eq]
    rfl
  rw [lhs, rhs]
  apply RegistersAgree.alu d dvalid
  have used : pairWrites d computed.2 = registersWritten (.addSubImm w o d n imm shift) := by
    cases w <;> cases o <;> rfl
  rw [used]
  exact kept

theorem add_shift_live {a b : State} {future : LiveMask} (w : Width) (o : AddSubOp) (d n m : Reg)
    (shift : ShiftType) (amount : Nat)
    (boundary : permitted (.addSubShift w o d n m shift amount) = true)
    (same : RegistersAgree a b (registersRead (.addSubShift w o d n m shift amount)))
    (kept : RegistersAgree a b (future &&& (~~~registersWritten (.addSubShift w o d n m shift amount)))) :
    RegistersAgree (execAddSubShift w o d n m shift amount a) (execAddSubShift w o d n m shift amount b) future := by
  have eqn := same.readWidth w n (Contains.union_left _ _)
  have eqm := same.readWidth w m (Contains.union_right _ _)
  have dvalid : d ≠ .gpr 31 := clobberable_real boundary
  let computed := evalAddSub w o (a.readReg w n) (shiftVal w (a.readReg w m) shift amount) none
  have lhs : execAddSubShift w o d n m shift amount a = writeALU a w d computed := rfl
  have rhs : execAddSubShift w o d n m shift amount b = writeALU b w d computed := by
    unfold computed
    rw [eqn, eqm]
    rfl
  rw [lhs, rhs]
  apply RegistersAgree.alu d dvalid
  have used : pairWrites d computed.2 = registersWritten (.addSubShift w o d n m shift amount) := by
    cases w <;> cases o <;> rfl
  rw [used]
  exact kept

theorem logical_imm_live {a b : State} {future : LiveMask} (w : Width) (o : LogicalOp) (d n : Reg)
    (mask : Addr) (boundary : permitted (.logicalImm w o d n mask) = true)
    (same : RegistersAgree a b (registersRead (.logicalImm w o d n mask)))
    (kept : RegistersAgree a b (future &&& (~~~registersWritten (.logicalImm w o d n mask)))) :
    RegistersAgree (execLogicalImm w o d n mask a) (execLogicalImm w o d n mask b) future := by
  have eq := same.readWidth w n (Contains.refl _)
  have dvalid : d ≠ .gpr 31 := clobberable_real boundary
  let computed := evalLogical w o (a.readReg w n) mask a.pstate
  have lhs : execLogicalImm w o d n mask a = writeALU a w d computed := rfl
  have rhs : execLogicalImm w o d n mask b = writeALU b w d computed := by
    unfold computed
    rw [eq, evalLogical_old w o _ _ a.pstate b.pstate]
    rfl
  rw [lhs, rhs]
  apply RegistersAgree.alu d dvalid
  have used : pairWrites d computed.2 = registersWritten (.logicalImm w o d n mask) := by
    cases w <;> cases o <;> rfl
  rw [used]
  exact kept

theorem logical_shift_live {a b : State} {future : LiveMask} (w : Width) (o : LogicalOp) (d n m : Reg)
    (shift : ShiftType) (amount : Nat)
    (boundary : permitted (.logicalShift w o d n m shift amount) = true)
    (same : RegistersAgree a b (registersRead (.logicalShift w o d n m shift amount)))
    (kept : RegistersAgree a b (future &&& (~~~registersWritten (.logicalShift w o d n m shift amount)))) :
    RegistersAgree (execLogicalShift w o d n m shift amount a) (execLogicalShift w o d n m shift amount b) future := by
  have eqn := same.readWidth w n (Contains.union_left _ _)
  have eqm := same.readWidth w m (Contains.union_right _ _)
  have dvalid : d ≠ .gpr 31 := clobberable_real boundary
  let computed := evalLogical w o (a.readReg w n) (shiftVal w (a.readReg w m) shift amount) a.pstate
  have lhs : execLogicalShift w o d n m shift amount a = writeALU a w d computed := rfl
  have rhs : execLogicalShift w o d n m shift amount b = writeALU b w d computed := by
    unfold computed
    rw [eqn, eqm, evalLogical_old w o _ _ a.pstate b.pstate]
    rfl
  rw [lhs, rhs]
  apply RegistersAgree.alu d dvalid
  have used : pairWrites d computed.2 = registersWritten (.logicalShift w o d n m shift amount) := by
    cases w <;> cases o <;> rfl
  rw [used]
  exact kept

theorem move_live {a b : State} {future : LiveMask} (w : Width) (o : MoveWideOp) (d : Reg)
    (imm : BitVec 16) (shift : Nat) (boundary : permitted (.moveWide w o d imm shift) = true)
    (same : RegistersAgree a b (registersRead (.moveWide w o d imm shift)))
    (kept : RegistersAgree a b (future &&& (~~~registersWritten (.moveWide w o d imm shift)))) :
    RegistersAgree (execMoveWide w o d imm shift a) (execMoveWide w o d imm shift b) future := by
  have dvalid : d ≠ .gpr 31 := clobberable_real boundary
  cases o
  · exact (kept.writeWidth d dvalid w _).advance
  · exact (kept.writeWidth d dvalid w _).advance
  · have eq := same.readWidth w d (Contains.refl _)
    simp only [execMoveWide, eq]
    exact (kept.writeWidth d dvalid w _).advance

theorem bitfield_live {a b : State} {future : LiveMask} (w : Width) (o : BitfieldOp) (d n : Reg)
    (immr imms : Nat) (boundary : permitted (.bitfield w o d n immr imms) = true)
    (same : RegistersAgree a b (registersRead (.bitfield w o d n immr imms)))
    (kept : RegistersAgree a b (future &&& (~~~registersWritten (.bitfield w o d n immr imms)))) :
    RegistersAgree (execBitfield w o d n immr imms a) (execBitfield w o d n immr imms b) future := by
  have dvalid : d ≠ .gpr 31 := clobberable_real boundary
  by_cases merge : o = .BFM
  · subst o
    have dst := same.readWidth w d (Contains.union_left _ _)
    have src := same.readWidth w n (Contains.union_right _ _)
    simp only [execBitfield, dst, src]
    exact (kept.writeWidth d dvalid w _).advance
  · have supported : registersRead (.bitfield w o d n immr imms) = reg n := by
      cases o <;> first | rfl | contradiction
    rw [supported] at same
    have src := same.readWidth w n (Contains.refl _)
    simp only [execBitfield, src,
      bitfield_dst w o (a.readReg w d) (b.readReg w d) (b.readReg w n) immr imms merge]
    exact (kept.writeWidth d dvalid w _).advance

theorem datatwo_live {a b : State} {future : LiveMask} (w : Width) (o : DataProc2Op) (d n m : Reg)
    (boundary : permitted (.dataProc2 w o d n m) = true)
    (same : RegistersAgree a b (registersRead (.dataProc2 w o d n m)))
    (kept : RegistersAgree a b (future &&& (~~~registersWritten (.dataProc2 w o d n m)))) :
    RegistersAgree (execDataProc2 w o d n m a) (execDataProc2 w o d n m b) future := by
  have dvalid : d ≠ .gpr 31 := clobberable_real boundary
  have eqn := same.readWidth w n (Contains.union_left _ _)
  have eqm := same.readWidth w m (Contains.union_right _ _)
  simp only [execDataProc2, eqn, eqm]
  exact (kept.writeWidth d dvalid w _).advance

theorem datathree_live {a b : State} {future : LiveMask} (w : Width) (o : DataProc3Op) (d n m acc : Reg)
    (boundary : permitted (.dataProc3 w o d n m acc) = true)
    (same : RegistersAgree a b (registersRead (.dataProc3 w o d n m acc)))
    (kept : RegistersAgree a b (future &&& (~~~registersWritten (.dataProc3 w o d n m acc)))) :
    RegistersAgree (execDataProc3 w o d n m acc a) (execDataProc3 w o d n m acc b) future := by
  have dvalid : d ≠ .gpr 31 := clobberable_real boundary
  have eqn := same.value n ((Contains.union_left _ _).trans (Contains.union_left _ _))
  have eqm := same.value m ((Contains.union_right _ _).trans (Contains.union_left _ _))
  have eqa := same.value acc (Contains.union_right _ _)
  simp only [execDataProc3, State.readReg32, eqn, eqm, eqa]
  exact (kept.writeWidth d dvalid w _).advance


end Snappy.CompressBlock.ARM64

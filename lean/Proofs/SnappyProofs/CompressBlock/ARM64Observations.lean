import SnappyProofs.CompressBlock.ARM64Trace

namespace Snappy.CompressBlock.ARM64

open Arm64

def AddressOperandsAgree (s t : State) : AddrMode → Prop
  | .Offset b _ | .UnscaledOffset b _ | .PreIndex b _ | .PostIndex b _ =>
    s.readReg64 b = t.readReg64 b
  | .RegOffset b i _ _ => s.readReg64 b = t.readReg64 b ∧ s.readReg64 i = t.readReg64 i

theorem evalAddrMode_agrees {s t : State} {mode : AddrMode}
    (agree : AddressOperandsAgree s t mode) : evalAddrMode s mode = evalAddrMode t mode := by
  cases mode <;> simp only [AddressOperandsAgree, evalAddrMode] at agree ⊢
  all_goals first | rw [agree] | rw [agree.1, agree.2]

def DataOperandsAgree (s t : State) : Instr → Prop
  | .ldr _ _ _ _ address | .ldp _ _ _ _ address | .str _ _ address | .stp _ _ _ address =>
    AddressOperandsAgree s t address
  | _ => True

theorem dataAccess_agrees {s t : State} {op : Instr}
    (agree : DataOperandsAgree s t op) :
    dataAccess s op = dataAccess t op := by
  cases op <;> try rfl
  all_goals simp only [DataOperandsAgree] at agree
  all_goals simp only [dataAccess, evalAddrMode_agrees agree]

/-- A successfully retired instruction advances to the next word,
except for the explicitly decoded control-transfer instructions. -/
def nextPC (s : State) : Instr → Addr
  | .b offset => s.pc + offset
  | .bCond cond offset => if ConditionHolds cond s.pstate then s.pc + offset else s.pc + 4
  | .cbz w nonzero rt offset =>
    let value := s.readReg w rt
    let take := if nonzero then (value == 0#64) != true else value == 0#64
    if take then s.pc + offset else s.pc + 4
  | .ret r => s.readReg64 r
  | _ => s.pc + 4

private theorem eval_nextPC {base : Addr} {s : State} {op : Instr}
    (allowed : permitted op = true) (success : ((program base).evalInst op s).status = .Running) :
    ((program base).evalInst op s).pc = nextPC s op := by
  cases op <;> try contradiction
  case ldr w size sign rt addr =>
    simp only [Program.evalInst, execInstWithSvc, execLdr, nextPC] at success ⊢
    split
    · rename_i fault
      simp [fault, State.setStatus] at success
    · rename_i aligned
      split
      · rename_i fault
        simp [aligned, fault, State.setStatus] at success
      · split <;> rfl
  case ldp w sign rt r' addr =>
    cases sign <;> cases w <;> simp only [Program.evalInst, execInstWithSvc, execLdp,
      Bool.false_eq_true, ite_false, ite_true, nextPC] at success ⊢
    all_goals
      split
      · rename_i fault
        simp [fault, State.setStatus] at success
      · rename_i aligned
        split
        · rename_i fault
          simp [aligned, fault, State.setStatus] at success
        · split <;> rfl
  case str size rt addr =>
    simp only [Program.evalInst, execInstWithSvc, execStr, nextPC] at success ⊢
    split
    · rename_i fault
      simp [fault, State.setStatus] at success
    · rename_i aligned
      split
      · rename_i fault
        simp [aligned, fault, State.setStatus] at success
      · split <;> rfl
  case stp w rt r' addr =>
    cases w <;> simp only [Program.evalInst, execInstWithSvc, execStp, nextPC] at success ⊢
    all_goals
      split
      · rename_i fault
        simp [fault, State.setStatus] at success
      · rename_i aligned
        split
        · rename_i fault
          simp [aligned, fault, State.setStatus] at success
        · split <;> rfl
  all_goals
    simp only [Program.evalInst, execInstWithSvc, nextPC, execAddSubImm, execAddSubShift,
      execLogicalImm, execLogicalShift, execMoveWide, execBitfield, execDataProc2, execDataProc3]
    first | rfl | (split <;> first | rfl | (split <;> rfl))

theorem Retirement.nextPC {base : Addr} {s t : State} {op : Instr}
    (retired : Retirement base op s t) : t.pc = nextPC s op := by
  have allowed := image_permitted retired.index
  rw [retired.opcode] at allowed
  rw [← retired.evaluated]
  exact eval_nextPC allowed (retired.evaluated.symm ▸ retired.afterRunning)

/-- Agreement of branch operands fixes the next retired instruction
address. The data-address premises concern only actual addressing
operands. -/
def ControlOperandsAgree (s t : State) : Instr → Prop
  | .bCond _ _ => s.pstate = t.pstate
  | .cbz _ _ rt _ | .ret rt => s.readReg64 rt = t.readReg64 rt
  | _ => True

private theorem nextPC_agrees {s t : State} {op : Instr} (pc : s.pc = t.pc)
    (agree : ControlOperandsAgree s t op) : nextPC s op = nextPC t op := by
  cases op <;> simp only [ControlOperandsAgree, nextPC, pc] at agree ⊢ <;> try rfl
  all_goals simp only [State.readReg, State.readReg32, agree] <;> rfl

/-- Per-retirement observations depend on the current PC and the
decoded control and address operands. -/
theorem Retirement.observation_agrees {base : Addr} {a b a' b' : State} {op : Instr}
    (left : Retirement base op a a') (right : Retirement base op b b')
    (pc : a.pc = b.pc) (addresses : DataOperandsAgree a b op) (control : ControlOperandsAgree a b op) :
    observation a a' op = observation b b' op := by
  simp only [observation, pc, dataAccess_agrees addresses, left.nextPC, right.nextPC, nextPC_agrees pc control]

end Snappy.CompressBlock.ARM64

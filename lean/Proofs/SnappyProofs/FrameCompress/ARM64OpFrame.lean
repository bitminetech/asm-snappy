import SnappyProofs.FrameCompress.ARM64Expected
import SnappyProofs.FrameCompress.ARM64Stores

namespace Snappy.FrameCompress.ARM64

open Arm64 SnappyProofs.ARM64Memory
open Snappy.UncompressBlock.ARM64 (Access)

/-- The integer and scalar memory instructions used by the three linked images. -/
def boundedOp : Instr → Bool
  | .ldr .. | .ldp .. | .str .. | .stp .. | .moveWide .. | .bitfield .. |
    .logicalImm .. | .logicalShift .. | .addSubImm .. | .addSubShift .. |
    .condSelect .. | .b .. | .bCond .. | .cbz .. | .bl .. | .ret .. |
    .adr .. | .extr .. | .dataProc2 .. | .dataProc3 .. => true
  | _ => false

def inRecordedWrite (s : State) (op : Instr) (a : Addr) : Prop :=
  ∃ event ∈ instructionAccess s op, event.kind = .write ∧ offsetByte event.base event.bytes a

private theorem permission_frame (memory : Memory) (width : MemWidth) (address value : Addr) :
    ∀ loc, (memory.writeSized width address value).perm loc = memory.perm loc :=
  sized_permissions memory width address value

structure OrdinaryEffects (s t : State) (op : Instr) : Prop where
  permissions : ∀ a, t.mem.perm a = s.mem.perm a
  outside : ∀ a, ¬inRecordedWrite s op a → t.mem.cells a = s.mem.cells a

private theorem singleStoreFrame (s : State) (width : MemWidth) (r : Reg) (mode : AddrMode) :
    OrdinaryEffects s (execStr width r mode s) (.str width r mode) := by
  by_cases aligned : checkAddrSPAligned s mode = true
  · rcases h : evalAddrMode s mode with ⟨address, wb⟩
    simp only [execStr, aligned, Bool.not_true, Bool.false_eq_true, ite_false, h]
    split
    · exact ⟨fun _ => rfl, fun _ _ => rfl⟩
    cases wb <;>
      refine ⟨permission_frame s.mem width _ _, ?_⟩ <;>
      intro a unrecorded <;>
      apply sized_outside <;>
      intro lane inside same <;>
      exact unrecorded ⟨⟨.write, (evalAddrMode s mode).1, width.bytes⟩,
        (by simp [instructionAccess, Snappy.UncompressBlock.ARM64.instructionAccess]),
        rfl, lane, inside, by simpa only [h] using same⟩
  · simp only [execStr, aligned, Bool.not_eq_true', ite_true]
    exact ⟨fun _ => rfl, fun _ _ => rfl⟩

set_option linter.unusedSimpArgs false in
private theorem pairStoreFrame (s : State) (width : RegWidth) (r r' : Reg) (mode : AddrMode) :
    OrdinaryEffects s (execStp width r r' mode s) (.stp width r r' mode) := by
  cases width <;> simp only [execStp]
  all_goals
    split
    · exact ⟨fun _ => rfl, fun _ _ => rfl⟩
    split
    · exact ⟨fun _ => rfl, fun _ _ => rfl⟩
    split
    all_goals
      refine ⟨fun a => by simp only [State.advancePC, State.writeReg64, State.setMem, sized_permissions], ?_⟩
      intro a unrecorded
      simp only [State.advancePC, State.writeReg64, State.setMem]
      rw [sized_outside, sized_outside]
      · intro i inside same
        exact unrecorded ⟨⟨.write, (evalAddrMode s mode).1, _⟩, by simp [instructionAccess, show (RegWidth.W32 == RegWidth.W32) = true from rfl,
          show (RegWidth.W64 == RegWidth.W32) = false from rfl], rfl, i, inside, same⟩
      · intro i inside same
        exact unrecorded ⟨⟨.write, (evalAddrMode s mode).1 + _, _⟩, by simp [instructionAccess, show (RegWidth.W32 == RegWidth.W32) = true from rfl,
          show (RegWidth.W64 == RegWidth.W32) = false from rfl], rfl, i, inside, same⟩

private theorem OrdinaryEffects.ofMemEq {s t : State} {op : Instr} (memory : t.mem = s.mem) :
    OrdinaryEffects s t op :=
  ⟨fun a => congrArg (fun m : Memory => m.perm a) memory,
    fun a _ => congrArg (fun m : Memory => m.cells a) memory⟩

theorem bounded_effects (base : Addr) (s : State) (op : Instr) (allowed : boundedOp op = true) :
    OrdinaryEffects s ((program base).evalInst op s) op := by
  cases op <;> try contradiction
  case str size r mode => exact singleStoreFrame s size r mode
  case stp width r r' mode => exact pairStoreFrame s width r r' mode
  case ldp w signed a b mode =>
    apply OrdinaryEffects.ofMemEq
    cases signed <;> cases w <;> simp only [Program.evalInst, execInstWithSvc, execLdp, Bool.false_eq_true, ite_true, ite_false]
    all_goals
      split
      · rfl
      · split
        · rfl
        · split <;> rfl
  all_goals apply OrdinaryEffects.ofMemEq
  all_goals
    simp only [Program.evalInst, execInstWithSvc, execLdr, execAddSubImm, execAddSubShift,
      execLogicalImm, execLogicalShift, execMoveWide, execBitfield, execCondSelect, execDataProc2, execDataProc3]
    first | rfl | (split <;> first | rfl | (split <;> first | rfl | (split <;> rfl)))

end Snappy.FrameCompress.ARM64

import SnappyProofs.CompressBlock.ARM64ABI
import SnappyProofs.ARM64Memory

namespace Snappy.CompressBlock.ARM64

open Arm64
open SnappyProofs.ARM64Memory

private theorem sized_perm (mem : Memory) (width : MemWidth) (dest addr value : Addr) :
    (mem.writeSized width dest value).perm addr = mem.perm addr := by
  cases width <;> simp only [Memory.writeSized, Memory.write16, Memory.write32, write8_perm, write64_perm]

private theorem eval_perm (base : Addr) (state : State) (op : Instr) (addr : Addr)
    (allowed : permitted op = true) :
    ((program base).evalInst op state).mem.perm addr = state.mem.perm addr := by
  cases op <;> try contradiction
  case ldr w size signed rt mode =>
    simp only [Program.evalInst, execInstWithSvc, execLdr]
    split
    · rfl
    · split
      · rfl
      · split <;> rfl
  case ldp w signed rt rt' mode =>
    cases signed <;> cases w <;> simp only [Program.evalInst, execInstWithSvc, execLdp,
      Bool.false_eq_true, ite_false, ite_true]
    all_goals
      split
      · rfl
      · split
        · rfl
        · split <;> rfl
  case str size rt mode =>
    simp only [Program.evalInst, execInstWithSvc, execStr]
    split
    · rfl
    · split
      · rfl
      · split <;> exact sized_perm _ _ _ _ _
  case stp w rt rt' mode =>
    cases w <;> simp only [Program.evalInst, execInstWithSvc, execStp]
    all_goals
      split
      · rfl
      · split
        · rfl
        · split <;> simp only [State.advancePC, State.writeReg64, State.setMem, sized_perm]
  all_goals
    simp only [Program.evalInst, execInstWithSvc, execAddSubImm, execAddSubShift,
      execLogicalImm, execLogicalShift, execMoveWide, execBitfield, execDataProc2, execDataProc3]
    first | rfl | (split <;> first | rfl | (split <;> rfl))

/-- The normalized mapping permissions are fixed throughout the linked
compressor, including during output and scratch writes. -/
theorem FetchedStep.permissions {base : Addr} {s t : State} (ret : FetchedStep base s t)
    (addr : Addr) : t.mem.perm addr = s.mem.perm addr := by
  cases ret with
  | @exec site op _ _ _ opcode evaluated =>
    have allowed := image_permitted site
    rw [opcode] at allowed
    rw [← evaluated]
    exact eval_perm base s op addr allowed

theorem FetchedSteps.permissions {base : Addr} {s t : State} (path : FetchedSteps base s t)
    (addr : Addr) : t.mem.perm addr = s.mem.perm addr := by
  induction path with
  | refl => rfl
  | step first _ rest => exact rest.trans (first.permissions addr)

end Snappy.CompressBlock.ARM64

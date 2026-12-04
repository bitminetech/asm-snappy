import SnappyProofs.CompressBlock.ARM64Trace
import SnappyProofs.ARM64Memory

namespace Snappy.CompressBlock.ARM64
open Arm64

def Access.Writes (location : Addr) : Access → Prop
  | .write addr count => ∃ i < count, location = addr + BitVec.ofNat 64 i
  | _ => False

def NoWriteAt (location : Addr) (trace : List Access) : Prop :=
  ∀ event ∈ trace, ¬event.Writes location

private theorem write_sized_outside (mem : Memory) (width : MemWidth) (dest loc : Addr)
    (value : Addr) (outside : ¬(Access.write dest width.bytes).Writes loc) :
    (mem.writeSized width dest value).cells loc = mem.cells loc := by
  have h (i : Nat) (fit : i < width.bytes) : loc ≠ dest + BitVec.ofNat 64 i :=
    fun eq => outside ⟨i, fit, eq⟩
  cases width
  · have distinct : loc ≠ dest := by
      have h0 := h 0 (by decide)
      simp only [BitVec.add_zero] at h0
      exact h0
    simp [Memory.writeSized, Memory.write8, distinct]
  · simp only [Memory.writeSized, Memory.write16, Memory.write8, h 0 (by decide),
      h 1 (by decide), ↓reduceIte]
  · simp only [Memory.writeSized, Memory.write32, Memory.write8, h 0 (by decide),
      h 1 (by decide), h 2 (by decide), h 3 (by decide), ↓reduceIte]
  · exact SnappyProofs.ARM64Memory.write64_cells_outside mem dest loc value h

private theorem eval_frame (base : Addr) (state : State) (op : Instr) (addr : Addr)
    (allowed : permitted op = true) (outside : NoWriteAt addr (dataAccess state op)) :
    ((program base).evalInst op state).mem.cells addr = state.mem.cells addr := by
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
    have absent := outside (.write (evalAddrMode state mode).1 size.bytes) (by simp [dataAccess])
    simp only [Program.evalInst, execInstWithSvc, execStr]
    split
    · rfl
    · split
      · rfl
      · split <;> exact write_sized_outside _ _ _ _ _ absent
  case stp w rt rt' mode =>
    let dest := (evalAddrMode state mode).1
    cases w
    case W32 =>
      have a : ¬(Access.write dest 4).Writes addr := outside _ (by
        change Access.write dest 4 ∈ [Access.write dest 4, Access.write (dest + 4#64) 4]
        simp)
      have b : ¬(Access.write (dest + 4#64) 4).Writes addr := outside _ (by
        change Access.write (dest + 4#64) 4 ∈ [Access.write dest 4, Access.write (dest + 4#64) 4]
        simp)
      simp only [Program.evalInst, execInstWithSvc, execStp]
      split
      · rfl
      · split
        · rfl
        · split <;> exact (write_sized_outside _ .W32 _ _ _ b).trans
            (write_sized_outside _ .W32 _ _ _ a)
    case W64 =>
      have a : ¬(Access.write dest 8).Writes addr := outside _ (by
        change Access.write dest 8 ∈ [Access.write dest 8, Access.write (dest + 8#64) 8]
        simp)
      have b : ¬(Access.write (dest + 8#64) 8).Writes addr := outside _ (by
        change Access.write (dest + 8#64) 8 ∈ [Access.write dest 8, Access.write (dest + 8#64) 8]
        simp)
      simp only [Program.evalInst, execInstWithSvc, execStp]
      split
      · rfl
      · split
        · rfl
        · split <;> exact (write_sized_outside _ .X64 _ _ _ b).trans
            (write_sized_outside _ .X64 _ _ _ a)
  all_goals
    simp only [Program.evalInst, execInstWithSvc, execAddSubImm, execAddSubShift,
      execLogicalImm, execLogicalShift, execMoveWide, execBitfield, execDataProc2, execDataProc3]
    first | rfl | (split <;> first | rfl | (split <;> rfl))

theorem Retirement.frame {base : Addr} {op : Instr} {s t : State} (ret : Retirement base op s t)
    (loc : Addr) (outside : NoWriteAt loc (observation s t op)) : t.mem.cells loc = s.mem.cells loc := by
  rw [← ret.evaluated]
  have allowed := image_permitted ret.index
  rw [ret.opcode] at allowed
  refine eval_frame base s op loc allowed ?_
  intro event seen
  exact outside event (by
    unfold observation
    exact List.mem_cons_of_mem _ (List.mem_append_left _ seen))

theorem Invocation.frame {base : Addr} {s t : State} {cnt : Nat} {trace : List Access}
    (run : Invocation base s t cnt trace) (loc : Addr) (outside : NoWriteAt loc trace) :
    t.mem.cells loc = s.mem.cells loc := by
  induction run with
  | returned last => exact last.frame loc outside
  | executed first _ rest ih =>
    exact (ih (fun a h => outside a (List.mem_append_right _ h))).trans
      (first.frame loc (fun a h => outside a (List.mem_append_left _ h)))

end Snappy.CompressBlock.ARM64

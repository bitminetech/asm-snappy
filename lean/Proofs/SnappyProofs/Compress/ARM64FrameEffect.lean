import SnappyProofs.Compress.ARM64Replay
import SnappyProofs.CompressBlock.ARM64Effects

namespace Snappy.Compress.ARM64
open Arm64
open Snappy.CompressBlock.ARM64 (dataAccess permitted NoWriteAt)
open SnappyProofs.ARM64Memory

private theorem write_sized_outside (mem : Memory) (width : MemWidth) (dest loc : Addr)
    (value : Addr) (outside : ¬(Snappy.CompressBlock.ARM64.Access.write dest width.bytes).Writes loc) :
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

theorem eval_frame (base : Addr) (state : State) (op : Instr) (addr : Addr)
    (allowed : Ordinary op = true ∨ permitted op = true) (outside : NoWriteAt addr (dataAccess state op)) :
    ((program base).evalInst op state).mem.cells addr = state.mem.cells addr := by
  cases op <;> try (rcases allowed with no | no <;> contradiction)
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
      have a : ¬(Snappy.CompressBlock.ARM64.Access.write dest 4).Writes addr := outside _ (by
        change Snappy.CompressBlock.ARM64.Access.write dest 4 ∈ [Snappy.CompressBlock.ARM64.Access.write dest 4, Snappy.CompressBlock.ARM64.Access.write (dest + 4#64) 4]
        simp)
      have b : ¬(Snappy.CompressBlock.ARM64.Access.write (dest + 4#64) 4).Writes addr := outside _ (by
        change Snappy.CompressBlock.ARM64.Access.write (dest + 4#64) 4 ∈ [Snappy.CompressBlock.ARM64.Access.write dest 4, Snappy.CompressBlock.ARM64.Access.write (dest + 4#64) 4]
        simp)
      simp only [Program.evalInst, execInstWithSvc, execStp]
      split
      · rfl
      · split
        · rfl
        · split <;> exact (write_sized_outside _ .W32 _ _ _ b).trans
            (write_sized_outside _ .W32 _ _ _ a)
    case W64 =>
      have a : ¬(Snappy.CompressBlock.ARM64.Access.write dest 8).Writes addr := outside _ (by
        change Snappy.CompressBlock.ARM64.Access.write dest 8 ∈ [Snappy.CompressBlock.ARM64.Access.write dest 8, Snappy.CompressBlock.ARM64.Access.write (dest + 8#64) 8]
        simp)
      have b : ¬(Snappy.CompressBlock.ARM64.Access.write (dest + 8#64) 8).Writes addr := outside _ (by
        change Snappy.CompressBlock.ARM64.Access.write (dest + 8#64) 8 ∈ [Snappy.CompressBlock.ARM64.Access.write dest 8, Snappy.CompressBlock.ARM64.Access.write (dest + 8#64) 8]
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
      execLogicalImm, execLogicalShift, execMoveWide, execBitfield, execDataProc2, execDataProc3, execCondSelect]
    first | rfl | (split <;> first | rfl | (split <;> rfl))

end Snappy.Compress.ARM64

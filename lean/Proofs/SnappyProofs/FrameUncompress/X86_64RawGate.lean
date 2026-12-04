import SnappyProofs.FrameUncompress.X86_64RawAdvance
import SnappyProofs.FrameUncompress.X86_64TagGate

namespace Snappy.FrameUncompress.X86_64

open X86
open Snappy.ReadLength.X86_64 (Access)

def CopyWidth.checkWidth : CopyWidth → Nat
  | .word => 4
  | .byte => 3

def CopyWidth.condition : CopyWidth → Cc
  | .word => .b
  | .byte => .e

def CopyWidth.afterCopy : CopyWidth → Nat
  | .word => 276
  | .byte => 297

def CopyWidth.checkCount (width : CopyWidth) : Instr :=
  match width with
  | .word => ⟨.bin .cmp .q (.reg .rdi) (.imm 8), 4⟩
  | .byte => testWord .rdi 3

def CopyWidth.countChecked (width : CopyWidth) (s : Cpu) : Cpu :=
  match width with
  | .word => compareWords s 4 s.regs.rdi 8#64
  | .byte => testedWord s .rdi 3

def CopyWidth.branchPC (width : CopyWidth) : Nat := width.guardPC + width.checkWidth

def CopyWidth.jumpOffset (width : CopyWidth) : Val :=
  BitVec.ofNat 64 width.afterCopy - BitVec.ofNat 64 (width.branchPC + 2)

def CopyWidth.checkBranch (width : CopyWidth) : Instr := ⟨.jcc width.condition width.jumpOffset, 2⟩

abbrev CopyWidth.tooSmall (width : CopyWidth) (s : Cpu) : Prop :=
  s.regs.rdi.toNat < width.size.bytes

def CopyWidth.guardEvents (width : CopyWidth) (base : Val) : List (List Access) :=
  [fetchEvent base width.guardPC width.checkWidth, fetchEvent base width.branchPC 2]

set_option maxRecDepth 25000 in
private theorem rows (width : CopyWidth) :
    CheckedRow width.guardPC width.checkCount ∧ CheckedRow width.branchPC width.checkBranch := by
  cases width <;> decide +kernel

private theorem countStep (width : CopyWidth) (s : Cpu) (live : s.ms = none) :
    step width.checkCount s = width.countChecked s := by
  cases width with
  | word => exact compareImmediate s live .rdi 8 4
  | byte => exact testWordStep s .rdi 3 live

private theorem carryFor (width : CopyWidth) (s : Cpu) :
    width.condition.eval (width.countChecked s).flags = decide (width.tooSmall s) := by
  cases width with
  | word => exact carryOfSub s.regs.rdi 8#64 s.flags
  | byte =>
    have zero := testedWordZero s .rdi 3
    change (testedWord s .rdi 3).flags.zf = decide (s.regs.rdi.toNat < 1)
    rw [zero]
    change decide (s.regs.rdi = 0#64) = decide (s.regs.rdi.toNat < 1)
    apply Bool.eq_iff_iff.mpr
    constructor
    · intro h
      have eq : s.regs.rdi = 0#64 := of_decide_eq_true h
      exact decide_eq_true (by rw [eq]; decide)
    · intro h
      have small : s.regs.rdi.toNat < 1 := of_decide_eq_true h
      have eq : s.regs.rdi = 0#64 := BitVec.eq_of_toNat_eq (by
        change s.regs.rdi.toNat = 0
        omega)
      exact decide_eq_true eq

set_option maxRecDepth 25000 in
theorem replayCopyGate {start : Invocation} (entry : Entry start) (width : CopyWidth) {s : Cpu}
    (pc : s.rip = start.place.code + BitVec.ofNat 64 width.guardPC) (live : s.ms = none)
    (memory : CellFrame start s.mem) :
    ∃ final, Path start.place.code (width.guardEvents start.place.code) s final ∧
      final.rip = start.place.code + BitVec.ofNat 64 (if width.tooSmall s then width.afterCopy else width.loadPC) ∧
      final.regs = s.regs ∧ final.mem = s.mem ∧ final.ms = none := by
  let seen := width.countChecked s
  have advanced : seen.rip = s.rip + BitVec.ofNat 64 width.checkWidth := by cases width <;> rfl
  have comparePC : seen.rip = start.place.code + BitVec.ofNat 64 width.branchPC := by
    rw [advanced, pc, BitVec.add_assoc, ← BitVec.ofNat_add]
    rfl
  have observe : instructionAccesses width.checkCount width.checkCount.len s =
      [⟨.fetch, s.rip, width.checkCount.len⟩] := by cases width <;> rfl
  have kept : seen.regs = s.regs := by cases width <;> rfl
  have cells : seen.mem = s.mem := by cases width <;> rfl
  have safe : seen.ms = none := by cases width <;> exact live
  have opWidth : width.checkCount.len = width.checkWidth := by cases width <;> rfl
  have p0 := fetchOnlyRow (before := s) (after := seen) entry (rows width).1 memory pc live safe
    (countStep width s live) observe
  have landing : BitVec.ofNat 64 (width.branchPC + 2) + width.jumpOffset = BitVec.ofNat 64 width.afterCopy := by
    unfold CopyWidth.jumpOffset
    rw [BitVec.add_comm, BitVec.sub_add_cancel]
  have bound : width.afterCopy < 567 := by cases width <;> decide
  have second := conditionalRow entry (rows width).2 comparePC safe (cells.symm ▸ memory) landing bound
  let final := seen.setRip (start.place.code + BitVec.ofNat 64
    (if width.condition.eval seen.flags then width.afterCopy else width.branchPC + 2))
  have toLoad : width.branchPC + 2 = width.loadPC := by cases width <;> rfl
  rw [opWidth] at p0
  refine ⟨final, p0.append second, ?_, kept, cells, safe⟩
  change start.place.code + BitVec.ofNat 64 (if width.condition.eval seen.flags then width.afterCopy else width.branchPC + 2) = _
  rw [toLoad, carryFor width s]
  by_cases short : width.tooSmall s <;> simp [short]

end Snappy.FrameUncompress.X86_64

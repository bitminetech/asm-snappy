import SnappyProofs.FrameUncompress.X86_64Rows

namespace Snappy.FrameUncompress.X86_64

open X86
open Snappy.ReadLength.X86_64 (Access)

def fetchEvent (code : Val) (offset width : Nat) : List Access :=
  [⟨.fetch, code + BitVec.ofNat 64 offset, width⟩]

theorem fetchOnlyRow {start : Invocation} {before after : Cpu} {offset : Nat} {instruction : Instr}
    (entry : Entry start) (row : CheckedRow offset instruction) (frame : CellFrame start before.mem)
    (pc : before.rip = start.place.code + BitVec.ofNat 64 offset) (live : before.ms = none) (safe : after.ms = none)
    (effect : step instruction before = after)
    (access : instructionAccesses instruction instruction.len before = [⟨.fetch, before.rip, instruction.len⟩]) :
    Path start.place.code [fetchEvent start.place.code offset instruction.len] before after := by
  have path := singleRow entry row frame pc live safe effect
  rwa [access, pc] at path

private theorem canonicalWrapperOffset {start : Invocation} (entry : Entry start) {offset : Nat} (inside : offset < 567) :
    canonical (start.place.code + BitVec.ofNat 64 offset) = true := by
  have member : start.place.wrapperCode ∈ start.place.codeRegions := by simp [Placement.codeRegions]
  exact (entry.codeValid member).2 offset inside

private theorem branchEffect (s : Cpu) (live : s.ms = none) (condition : Cc) (delta : Val) (length : Nat)
    (destination : canonical (s.rip + BitVec.ofNat 64 length + delta) = true) :
    step ⟨.jcc condition delta, length⟩ s =
      s.setRip (if condition.eval s.flags then s.rip + BitVec.ofNat 64 length + delta
        else s.rip + BitVec.ofNat 64 length) := by
  simp [step, Cpu.stopped, live, Cpu.setRipChecked, destination, Cpu.setRip]
  split <;> rfl

theorem conditionalRow {start : Invocation} {s : Cpu} {offset length target : Nat} {cc : Cc} {delta : Val}
    (entry : Entry start) (row : CheckedRow offset ⟨.jcc cc delta, length⟩)
    (pc : s.rip = start.place.code + BitVec.ofNat 64 offset) (live : s.ms = none) (frame : CellFrame start s.mem)
    (lands : BitVec.ofNat 64 (offset + length) + delta = BitVec.ofNat 64 target) (within : target < 567) :
    let next := s.setRip (start.place.code + BitVec.ofNat 64 (if cc.eval s.flags then target else offset + length))
    Path start.place.code [fetchEvent start.place.code offset length] s next := by
  have advance : s.rip + BitVec.ofNat 64 length = start.place.code + BitVec.ofNat 64 (offset + length) := by
    rw [pc, BitVec.add_assoc, BitVec.ofNat_add]
  have jump : s.rip + BitVec.ofNat 64 length + delta = start.place.code + BitVec.ofNat 64 target := by
    rw [advance, BitVec.add_assoc, lands]
  have destination : canonical (s.rip + BitVec.ofNat 64 length + delta) = true := by
    rw [jump]
    exact canonicalWrapperOffset entry within
  dsimp only
  refine fetchOnlyRow (before := s)
    (after := s.setRip (start.place.code + BitVec.ofNat 64 (if cc.eval s.flags then target else offset + length)))
    entry row frame pc live live ?_ rfl
  rw [branchEffect s live cc delta length destination]
  cases cc.eval s.flags
  · simp only [Bool.false_eq_true, ite_false, advance]
  · simp only [ite_true, jump]

theorem jumpRow {start : Invocation} {s : Cpu} {offset length target : Nat} {delta : Val}
    (entry : Entry start) (row : CheckedRow offset ⟨.jmp (.rel delta), length⟩)
    (pc : s.rip = start.place.code + BitVec.ofNat 64 offset) (live : s.ms = none) (frame : CellFrame start s.mem)
    (lands : BitVec.ofNat 64 (offset + length) + delta = BitVec.ofNat 64 target) (within : target < 567) :
    Path start.place.code [fetchEvent start.place.code offset length]
      s (s.setRip (start.place.code + BitVec.ofNat 64 target)) := by
  have advance : s.rip + BitVec.ofNat 64 length = start.place.code + BitVec.ofNat 64 (offset + length) := by
    rw [pc, BitVec.add_assoc, BitVec.ofNat_add]
  have next : s.rip + BitVec.ofNat 64 length + delta = start.place.code + BitVec.ofNat 64 target := by
    rw [advance, BitVec.add_assoc, lands]
  have canonicalTarget := canonicalWrapperOffset entry within
  refine fetchOnlyRow (before := s) (after := s.setRip (start.place.code + BitVec.ofNat 64 target))
    entry row frame pc live live ?_ rfl
  simp [step, Cpu.stopped, live, Cpu.setRipChecked, next, canonicalTarget, Cpu.setRip]

end Snappy.FrameUncompress.X86_64

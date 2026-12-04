import SnappyProofs.FrameUncompress.X86_64RawRows
import SnappyProofs.FrameUncompress.X86_64ControlRows

namespace Snappy.FrameUncompress.X86_64

open X86
open Snappy.ReadLength.X86_64 (Access)

def CopyWidth.advancePC : CopyWidth → Nat
  | .word => 262
  | .byte => 286

def CopyWidth.advanceSize : CopyWidth → Nat
  | .word => 4
  | .byte => 3

def CopyWidth.guardPC : CopyWidth → Nat
  | .word => 250
  | .byte => 276

def CopyWidth.stepAmount (width : CopyWidth) : Val := BitVec.ofNat 64 width.size.bytes

def CopyWidth.nextPointer (width : CopyWidth) (r : GPR) : Instr :=
  match width with
  | .word => ⟨.bin .add .q (.reg r) (.imm 8), 4⟩
  | .byte => ⟨.un .inc .q (.reg r), 3⟩

def CopyWidth.reduceRemaining : CopyWidth → Instr
  | .word => ⟨.bin .sub .q (.reg .rdi) (.imm 8), 4⟩
  | .byte => ⟨.un .dec .q (.reg .rdi), 3⟩

def CopyWidth.backPC (width : CopyWidth) : Nat := width.advancePC + 3 * width.advanceSize

def CopyWidth.backDelta (width : CopyWidth) : Val :=
  BitVec.ofNat 64 width.guardPC - BitVec.ofNat 64 (width.backPC + 2)

def CopyWidth.back (width : CopyWidth) : Instr := ⟨.jmp (.rel width.backDelta), 2⟩

def CopyWidth.nextRegs (width : CopyWidth) (s : Cpu) : Regs :=
  ((s.regs.set .rsi (s.regs.rsi + width.stepAmount)).set .rdx (s.regs.rdx + width.stepAmount)).set
    .rdi (s.regs.rdi - width.stepAmount)

set_option maxRecDepth 25000 in
private theorem rows (width : CopyWidth) :
    CheckedRow width.advancePC (width.nextPointer .rsi) ∧
    CheckedRow (width.advancePC + width.advanceSize) (width.nextPointer .rdx) ∧
    CheckedRow (width.advancePC + 2 * width.advanceSize) width.reduceRemaining ∧
    CheckedRow width.backPC width.back := by
  cases width <;> decide +kernel

set_option linter.unusedSimpArgs false in
private theorem advancePointer (width : CopyWidth) (s : Cpu) (r : GPR) (live : s.ms = none) :
    let next := step (width.nextPointer r) s
    next.regs = s.regs.set r (s.regs.get r + width.stepAmount) ∧
    next.rip = s.rip + BitVec.ofNat 64 width.advanceSize ∧ next.mem = s.mem ∧ next.ms = none := by
  cases width <;>
    simp [CopyWidth.nextPointer, CopyWidth.stepAmount, CopyWidth.size, CopyWidth.advanceSize, Size.bytes,
      step, Cpu.stopped, live, Op.lockIllegal, Operand.isMem, wellFormed2, Cpu.readOperand, Cpu.writeOperand,
      Cpu.getReg, Cpu.setReg, Cpu.setRip, Cpu.setFlags, Flags.addResult, Value.writeView, Value.trunc_q]

set_option linter.unusedSimpArgs false in
private theorem reduceCount (width : CopyWidth) (s : Cpu) (live : s.ms = none) :
    let next := step width.reduceRemaining s
    next.regs = s.regs.set .rdi (s.regs.rdi - width.stepAmount) ∧
    next.rip = s.rip + BitVec.ofNat 64 width.advanceSize ∧ next.mem = s.mem ∧ next.ms = none := by
  cases width <;>
    simp [CopyWidth.reduceRemaining, CopyWidth.stepAmount, CopyWidth.size, CopyWidth.advanceSize, Size.bytes,
      step, Cpu.stopped, live, Op.lockIllegal, Operand.isMem, wellFormed2, Cpu.readOperand, Cpu.writeOperand,
      Cpu.getReg, Cpu.setReg, Cpu.setRip, Cpu.setFlags, Regs.get, Flags.subResult, Value.writeView, Value.trunc_q]

def CopyWidth.advanceEvents (width : CopyWidth) (base : Val) : List (List Access) :=
  [fetchEvent base width.advancePC width.advanceSize,
    fetchEvent base (width.advancePC + width.advanceSize) width.advanceSize,
    fetchEvent base (width.advancePC + 2 * width.advanceSize) width.advanceSize,
    fetchEvent base width.backPC 2]

set_option maxRecDepth 23000 in
theorem replayCopyAdvance {start : Invocation} (entry : Entry start) (width : CopyWidth) {s : Cpu}
    (pc : s.rip = start.place.code + BitVec.ofNat 64 width.advancePC) (live : s.ms = none)
    (memory : CellFrame start s.mem) :
    ∃ final, Path start.place.code (width.advanceEvents start.place.code) s final ∧
      final.rip = start.place.code + BitVec.ofNat 64 width.guardPC ∧
      final.regs = width.nextRegs s ∧ final.mem = s.mem ∧ final.ms = none := by
  let a := step (width.nextPointer .rsi) s
  obtain ⟨aReg, aRip, aMem, aLive⟩ := advancePointer width s .rsi live
  have aPC : a.rip = start.place.code + BitVec.ofNat 64 (width.advancePC + width.advanceSize) := by
    rw [aRip, pc, BitVec.add_assoc, BitVec.ofNat_add]
  let b := step (width.nextPointer .rdx) a
  obtain ⟨bReg, bRip, bMem, bLive⟩ := advancePointer width a .rdx aLive
  have bPC : b.rip = start.place.code + BitVec.ofNat 64 (width.advancePC + 2 * width.advanceSize) := by
    rw [bRip, aPC, BitVec.add_assoc, ← BitVec.ofNat_add]
    congr 2
    omega
  let c := step width.reduceRemaining b
  obtain ⟨cReg, cRip, cMem, cLive⟩ := reduceCount width b bLive
  have cPC : c.rip = start.place.code + BitVec.ofNat 64 width.backPC := by
    rw [cRip, bPC, BitVec.add_assoc, ← BitVec.ofNat_add]
    unfold CopyWidth.backPC
    congr 2
    omega
  have widthPointer (r : GPR) : (width.nextPointer r).len = width.advanceSize := by cases width <;> rfl
  have widthCount : width.reduceRemaining.len = width.advanceSize := by cases width <;> rfl
  have obs (r : GPR) (t : Cpu) :
      instructionAccesses (width.nextPointer r) (width.nextPointer r).len t = [⟨.fetch, t.rip, (width.nextPointer r).len⟩] := by
    cases width <;> rfl
  have obsCount :
      instructionAccesses width.reduceRemaining width.reduceRemaining.len b = [⟨.fetch, b.rip, width.reduceRemaining.len⟩] := by
    cases width <;> rfl
  obtain ⟨r0, r1, r2, r3⟩ := rows width
  have p0 := fetchOnlyRow (before := s) (after := a) entry r0 memory pc live aLive rfl (obs .rsi s)
  have p1 := fetchOnlyRow (before := a) (after := b) entry r1 (aMem.symm ▸ memory) aPC aLive bLive rfl (obs .rdx a)
  have p2 := fetchOnlyRow (before := b) (after := c) entry r2 ((bMem.trans aMem).symm ▸ memory) bPC bLive cLive rfl obsCount
  have endMem := cMem.trans (bMem.trans aMem)
  have lands : BitVec.ofNat 64 (width.backPC + 2) + width.backDelta = BitVec.ofNat 64 width.guardPC := by
    unfold CopyWidth.backDelta
    rw [BitVec.add_comm, BitVec.sub_add_cancel]
  have target : width.guardPC < 567 := by cases width <;> decide
  have p3 := jumpRow entry r3 cPC cLive (endMem.symm ▸ memory) lands target
  let final := c.setRip (start.place.code + BitVec.ofNat 64 width.guardPC)
  rw [widthPointer] at p0 p1
  rw [widthCount] at p2
  refine ⟨final, p0.append (p1.append (p2.append p3)), rfl, ?_, endMem, cLive⟩
  change c.regs = _
  rw [cReg, bReg, aReg]
  rfl

end Snappy.FrameUncompress.X86_64

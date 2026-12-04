import SnappyProofs.FrameUncompress.X86_64ControlRows
import SnappyProofs.CompressBlock.X86_64Return

namespace Snappy.FrameUncompress.X86_64

open X86
open Snappy.CompressBlock.X86_64 (popState pop_eval returnState return_eval)
open Snappy.ReadLength.X86_64 (Access containsOffset)

def releaseStack (s : Cpu) : Cpu :=
  move (s.setFlags (Flags.add .q s.regs.rsp 56#64 s.flags)) 4 .q .rsp (s.regs.rsp + 56#64)

set_option linter.unusedSimpArgs false in
theorem releaseStackStep (s : Cpu) (live : s.ms = none) :
    step ⟨.bin .add .q (.reg .rsp) (.imm 56), 4⟩ s = releaseStack s := by
  simp [step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.getReg,
    Cpu.writeOperand, Cpu.setReg, Cpu.setRip, Cpu.setFlags, Flags.addResult,
    Value.trunc_q, Value.writeView, releaseStack, move, Regs.get]

private theorem popRow {start : Invocation} {s : Cpu} {offset length : Nat} {r : GPR}
    (entry : Entry start) (row : CheckedRow offset ⟨.pop .q (.reg r), length⟩) (memory : CellFrame start s.mem)
    (pc : s.rip = start.place.code + BitVec.ofNat 64 offset) (live : s.ms = none) :
    Path start.place.code
      [fetchEvent start.place.code offset length ++ [⟨.read, s.regs.rsp, 8⟩]] s (popState s r length) := by
  have path := singleRow (before := s) (after := popState s r length) entry row memory pc live live (pop_eval s r length live)
  change Path start.place.code [[⟨.fetch, s.rip, length⟩, ⟨.read, s.regs.rsp, 8⟩]] s (popState s r length) at path
  rwa [pc] at path

private theorem returnRow {start : Invocation} {s : Cpu} {offset : Nat}
    (entry : Entry start) (row : CheckedRow offset ⟨.ret, 1⟩) (memory : CellFrame start s.mem)
    (pc : s.rip = start.place.code + BitVec.ofNat 64 offset) (live : s.ms = none)
    (canonicalTarget : canonical (s.mem.readSize .q s.regs.rsp) = true) :
    Path start.place.code
      [fetchEvent start.place.code offset 1 ++ [⟨.read, s.regs.rsp, 8⟩]] s (returnState s) := by
  have path := singleRow (before := s) (after := returnState s) entry row memory pc live live
    (return_eval s 1 live canonicalTarget)
  change Path start.place.code [[⟨.fetch, s.rip, 1⟩, ⟨.read, s.regs.rsp, 8⟩]] s (returnState s) at path
  rwa [pc] at path

set_option maxRecDepth 25000 in
private theorem exitRows :
    CheckedRow 552 ⟨.bin .add .q (.reg .rsp) (.imm 56), 4⟩ ∧
    CheckedRow 556 ⟨.pop .q (.reg .r15), 2⟩ ∧ CheckedRow 558 ⟨.pop .q (.reg .r14), 2⟩ ∧
    CheckedRow 560 ⟨.pop .q (.reg .r13), 2⟩ ∧ CheckedRow 562 ⟨.pop .q (.reg .r12), 2⟩ ∧
    CheckedRow 564 ⟨.pop .q (.reg .rbp), 1⟩ ∧ CheckedRow 565 ⟨.pop .q (.reg .rbx), 1⟩ ∧
    CheckedRow 566 ⟨.ret, 1⟩ := by decide +kernel

def exitEvents (p : Placement) : List (List Access) :=
  [fetchEvent p.code 552 4,
    fetchEvent p.code 556 2 ++ [⟨.read, p.frameStart + 64#64, 8⟩],
    fetchEvent p.code 558 2 ++ [⟨.read, p.frameStart + 72#64, 8⟩],
    fetchEvent p.code 560 2 ++ [⟨.read, p.frameStart + 80#64, 8⟩],
    fetchEvent p.code 562 2 ++ [⟨.read, p.frameStart + 88#64, 8⟩],
    fetchEvent p.code 564 1 ++ [⟨.read, p.frameStart + 96#64, 8⟩],
    fetchEvent p.code 565 1 ++ [⟨.read, p.frameStart + 104#64, 8⟩],
    fetchEvent p.code 566 1 ++ [⟨.read, p.frameStart + 112#64, 8⟩]]

structure SaveSlots (start : Invocation) (mem : Mem) : Prop where
  r15 : mem.readSize .q (start.place.frameStart + 64#64) = start.cpu.regs.r15
  r14 : mem.readSize .q (start.place.frameStart + 72#64) = start.cpu.regs.r14
  r13 : mem.readSize .q (start.place.frameStart + 80#64) = start.cpu.regs.r13
  r12 : mem.readSize .q (start.place.frameStart + 88#64) = start.cpu.regs.r12
  rbp : mem.readSize .q (start.place.frameStart + 96#64) = start.cpu.regs.rbp
  rbx : mem.readSize .q (start.place.frameStart + 104#64) = start.cpu.regs.rbx


private theorem popStage {start : Invocation} {s : Cpu} {r : GPR} {offset length : Nat}
    (entry : Entry start) (row : CheckedRow offset ⟨.pop .q (.reg r), length⟩) (memory : CellFrame start s.mem)
    (pc : s.rip = start.place.code + BitVec.ofNat 64 offset) (live : s.ms = none) :
    ∃ after, Path start.place.code [fetchEvent start.place.code offset length ++ [⟨.read, s.regs.rsp, 8⟩]] s after ∧
      after.rip = start.place.code + BitVec.ofNat 64 (offset + length) ∧
      after.regs = (s.regs.set .rsp (s.regs.rsp + 8#64)).set r (s.mem.readSize .q s.regs.rsp) ∧
      after.mem = s.mem ∧ after.flags = s.flags ∧ after.ms = none := by
  refine ⟨popState s r length, popRow entry row memory pc live, ?_, rfl, rfl, rfl, live⟩
  change s.rip + BitVec.ofNat 64 length = _
  rw [pc, BitVec.add_assoc, BitVec.ofNat_add]

set_option maxRecDepth 25000 in
set_option maxHeartbeats 8000000 in
theorem replayExit {start : Invocation} (entry : Entry start) {s : Cpu}
    (pc : s.rip = start.place.code + 552#64) (stack : s.regs.rsp = start.place.frameStart + 8#64)
    (live : s.ms = none) (memory : CellFrame start s.mem) (slots : SaveSlots start s.mem)
    (direction : s.flags.df = start.cpu.flags.df) :
    ∃ final, Path start.place.code (exitEvents start.place) s final ∧ final.ms = none ∧
      final.rip = returnAddress start ∧ final.mem = s.mem ∧ final.regs.rax = s.regs.rax ∧
      ABI start {start with cpu := final} := by
  obtain ⟨row0, row1, row2, row3, row4, row5, row6, row7⟩ := exitRows
  let a := releaseStack s
  have aPC : a.rip = start.place.code + 556#64 := by
    change s.rip + 4#64 = _
    rw [pc, BitVec.add_assoc] <;> rfl
  have aSP : a.regs.rsp = start.place.frameStart + 64#64 := by
    change s.regs.rsp + 56#64 = _
    rw [stack, BitVec.add_assoc] <;> rfl
  have aMem : a.mem = s.mem := rfl
  have aLive : a.ms = none := live
  have aDF : a.flags.df = start.cpu.flags.df := direction
  have p0 := fetchOnlyRow (before := s) (after := a) entry row0 memory pc live aLive (releaseStackStep s live) rfl
  obtain ⟨b, p1, bPC, bRegs, bMemory, bFlags, bLive⟩ :=
    popStage entry row1 (aMem.symm ▸ memory) aPC aLive
  have bSP : b.regs.rsp = start.place.frameStart + 72#64 := by
    rw [bRegs]
    change a.regs.rsp + 8#64 = _
    rw [aSP, BitVec.add_assoc] <;> rfl
  have bMem : b.mem = s.mem := bMemory.trans aMem
  have bDF : b.flags.df = start.cpu.flags.df := (congrArg Flags.df bFlags).trans aDF
  rw [aSP] at p1
  obtain ⟨c, p2, cPC, cRegs, cMemory, cFlags, cLive⟩ :=
    popStage entry row2 (bMem.symm ▸ memory) bPC bLive
  have cSP : c.regs.rsp = start.place.frameStart + 80#64 := by
    rw [cRegs]
    change b.regs.rsp + 8#64 = _
    rw [bSP, BitVec.add_assoc] <;> rfl
  have cMem : c.mem = s.mem := cMemory.trans bMem
  have cDF : c.flags.df = start.cpu.flags.df := (congrArg Flags.df cFlags).trans bDF
  rw [bSP] at p2
  obtain ⟨d, p3, dPC, dRegs, dMemory, dFlags, dLive⟩ :=
    popStage entry row3 (cMem.symm ▸ memory) cPC cLive
  have dSP : d.regs.rsp = start.place.frameStart + 88#64 := by
    rw [dRegs]
    change c.regs.rsp + 8#64 = _
    rw [cSP, BitVec.add_assoc] <;> rfl
  have dMem : d.mem = s.mem := dMemory.trans cMem
  have dDF : d.flags.df = start.cpu.flags.df := (congrArg Flags.df dFlags).trans cDF
  rw [cSP] at p3
  obtain ⟨e, p4, ePC, eRegs, eMemory, eFlags, eLive⟩ :=
    popStage entry row4 (dMem.symm ▸ memory) dPC dLive
  have eSP : e.regs.rsp = start.place.frameStart + 96#64 := by
    rw [eRegs]
    change d.regs.rsp + 8#64 = _
    rw [dSP, BitVec.add_assoc] <;> rfl
  have eMem : e.mem = s.mem := eMemory.trans dMem
  have eDF : e.flags.df = start.cpu.flags.df := (congrArg Flags.df eFlags).trans dDF
  rw [dSP] at p4
  obtain ⟨f, p5, fPC, fRegs, fMemory, fFlags, fLive⟩ :=
    popStage entry row5 (eMem.symm ▸ memory) ePC eLive
  have fSP : f.regs.rsp = start.place.frameStart + 104#64 := by
    rw [fRegs]
    change e.regs.rsp + 8#64 = _
    rw [eSP, BitVec.add_assoc] <;> rfl
  have fMem : f.mem = s.mem := fMemory.trans eMem
  have fDF : f.flags.df = start.cpu.flags.df := (congrArg Flags.df fFlags).trans eDF
  rw [eSP] at p5
  obtain ⟨g, p6, gPC, gRegs, gMemory, gFlags, gLive⟩ :=
    popStage entry row6 (fMem.symm ▸ memory) fPC fLive
  have gSP : g.regs.rsp = start.place.frameStart + 112#64 := by
    rw [gRegs]
    change f.regs.rsp + 8#64 = _
    rw [fSP, BitVec.add_assoc] <;> rfl
  have gMem : g.mem = s.mem := gMemory.trans fMem
  have gDF : g.flags.df = start.cpu.flags.df := (congrArg Flags.df gFlags).trans fDF
  rw [fSP] at p6
  have retSlot : start.place.returnSlot ∈ start.place.borrowed := by simp [Placement.borrowed]
  have inside : start.place.returnSlot.contains (start.place.frameStart + 112#64) 8 := by
    have contained := containsOffset (entry.borrowedValid retSlot) (offset := 0) (width := 8)
      (by change 0 + 8 ≤ 8; decide) (by decide)
    simpa only [BitVec.add_zero, Placement.returnSlot] using contained
  have readReturn : s.mem.readSize .q (start.place.frameStart + 112#64) = returnAddress start :=
    memory.borrowedRead (size := .q) entry retSlot inside
  have retWord : g.mem.readSize .q g.regs.rsp = returnAddress start := by rw [gMem, gSP, readReturn]
  have target : canonical (g.mem.readSize .q g.regs.rsp) = true := by rw [retWord]; exact entry.returnCanonical
  have p7 := returnRow (s := g) entry row7 (gMem.symm ▸ memory) gPC gLive target
  rw [gSP] at p7
  let final := returnState g
  refine ⟨final, p0.append (p1.append (p2.append (p3.append (p4.append (p5.append (p6.append p7)))))), gLive,
    retWord, gMem, ?_, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, gDF⟩⟩
  · change g.regs.rax = _
    simp only [gRegs, fRegs, eRegs, dRegs, cRegs, bRegs, Regs.set]
    rfl
  · change g.regs.rsp + 8#64 = _
    rw [gSP, entry.stackArg]
    rfl
  · change g.regs.rbx = _
    simp only [gRegs, Regs.set, fMem, fSP, slots.rbx]
  · change g.regs.rbp = _
    simp only [gRegs, fRegs, Regs.set, eMem, eSP, slots.rbp]
  · change g.regs.r12 = _
    simp only [gRegs, fRegs, eRegs, Regs.set, dMem, dSP, slots.r12]
  · change g.regs.r13 = _
    simp only [gRegs, fRegs, eRegs, dRegs, Regs.set, cMem, cSP, slots.r13]
  · change g.regs.r14 = _
    simp only [gRegs, fRegs, eRegs, dRegs, cRegs, Regs.set, bMem, bSP, slots.r14]
  · change g.regs.r15 = _
    simp only [gRegs, fRegs, eRegs, dRegs, cRegs, bRegs, Regs.set, aMem, aSP, slots.r15]

end Snappy.FrameUncompress.X86_64

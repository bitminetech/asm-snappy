import SnappyProofs.FrameUncompress.X86_64Memory

namespace Snappy.FrameUncompress.X86_64

open X86
open Snappy.ReadLength.X86_64 (Access Region Site containsOffset)

def pushed (s : Cpu) (reg : GPR) (length : Nat) : Cpu :=
  (s.push .q (s.regs.get reg)).setRip (s.rip + BitVec.ofNat 64 length)

private theorem pushEffect (s : Cpu) (reg : GPR) (length : Nat) (live : s.ms = none) :
    step ⟨.push .q (.reg reg), length⟩ s = pushed s reg length := by
  simp [pushed, step, Cpu.stopped, live, Cpu.readOperand, Cpu.getReg, Cpu.setRip]

def savedBank (s : Cpu) : Cpu :=
  pushed (pushed (pushed (pushed (pushed (pushed s .rbx 1) .rbp 1) .r12 2) .r13 2) .r14 2) .r15 2

def saveTrace (base sp : Val) : List (List Access) :=
  [[⟨.fetch, base, 1⟩, ⟨.write, sp - 8#64, 8⟩],
   [⟨.fetch, base + 1#64, 1⟩, ⟨.write, sp - 16#64, 8⟩],
   [⟨.fetch, base + 2#64, 2⟩, ⟨.write, sp - 24#64, 8⟩],
   [⟨.fetch, base + 4#64, 2⟩, ⟨.write, sp - 32#64, 8⟩],
   [⟨.fetch, base + 6#64, 2⟩, ⟨.write, sp - 40#64, 8⟩],
   [⟨.fetch, base + 8#64, 2⟩, ⟨.write, sp - 48#64, 8⟩]]

private theorem pushAt {start : Invocation} {s : Cpu} {reg : GPR} {length depth offset : Nat} {bytes : List UInt8}
    (entry : Entry start) (encoded : siteAt offset = some ⟨offset, bytes, ⟨.push .q (.reg reg), length⟩⟩)
    (memory : StackFrame start s.mem) (live : s.ms = none) (pc : s.rip = start.place.code + BitVec.ofNat 64 offset)
    (sp : s.regs.rsp = start.cpu.regs.rsp - BitVec.ofNat 64 (8 * depth)) (fits : depth < 6) :
    Path start.place.code [wrapperAccesses ⟨offset, bytes, ⟨.push .q (.reg reg), length⟩⟩ s] s (pushed s reg length) ∧
      StackFrame start (pushed s reg length).mem ∧
      (pushed s reg length).rip = start.place.code + BitVec.ofNat 64 (offset + length) ∧
      (pushed s reg length).regs.rsp = start.cpu.regs.rsp - BitVec.ofNat 64 (8 * (depth + 1)) := by
  have address : s.regs.rsp - 8#64 = start.cpu.regs.rsp - BitVec.ofNat 64 (8 * (depth + 1)) := by
    rw [sp, Nat.mul_add, ← BitVec.ofNat_add_ofNat]
    bv_omega
  have stackRoom : start.place.scratch.valid := entry.mutableValid (by simp [Placement.mutable])
  have slot : start.place.scratch.contains (s.regs.rsp - 8#64) 8 := by
    rw [address, entry.stackArg]
    have closed : 112 - 8 * (depth + 1) + 8 * (depth + 1) = 112 := by omega
    have pointer : start.place.returnSlot.base - BitVec.ofNat 64 (8 * (depth + 1)) =
        start.place.frameStart + BitVec.ofNat 64 (112 - 8 * (depth + 1)) := by
      change start.place.frameStart + 112#64 - BitVec.ofNat 64 (8 * (depth + 1)) = _
      have part := congrArg (BitVec.ofNat 64) closed
      rw [BitVec.ofNat_add] at part
      change _ = 112#64 at part
      bv_omega
    rw [pointer]
    exact containsOffset stackRoom (by change 112 - 8 * (depth + 1) + 8 ≤ 112; omega) (by decide)
  have keeps : StackFrame start (pushed s reg length).mem := by
    change StackFrame start (s.mem.writeSize .q (s.regs.rsp - 8#64) (s.regs.get reg))
    exact memory.store entry slot _
  refine ⟨.step (retireWrapper (before := s) (after := pushed s reg length) encoded
      (memory.cells.wrapperImage entry) pc live live (pushEffect _ _ _ live)) (.done _),
    keeps, ?_, address⟩
  change s.rip + BitVec.ofNat 64 length = _
  rw [pc, BitVec.add_assoc, BitVec.ofNat_add]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 18000000 in
theorem saveRegisters {start : Invocation} (entry : Entry start) :
    Path start.place.code (saveTrace start.place.code start.cpu.regs.rsp) start.cpu (savedBank start.cpu) ∧
      StackFrame start (savedBank start.cpu).mem ∧ (savedBank start.cpu).rip = start.place.code + 10#64 ∧
      (savedBank start.cpu).regs.rsp = start.cpu.regs.rsp - 48#64 := by
  have e0 : siteAt 0 = some ⟨0, [0x53], ⟨.push .q (.reg .rbx), 1⟩⟩ := by decide +kernel
  have e1 : siteAt 1 = some ⟨1, [0x55], ⟨.push .q (.reg .rbp), 1⟩⟩ := by decide +kernel
  have e2 : siteAt 2 = some ⟨2, [0x41, 0x54], ⟨.push .q (.reg .r12), 2⟩⟩ := by decide +kernel
  have e3 : siteAt 4 = some ⟨4, [0x41, 0x55], ⟨.push .q (.reg .r13), 2⟩⟩ := by decide +kernel
  have e4 : siteAt 6 = some ⟨6, [0x41, 0x56], ⟨.push .q (.reg .r14), 2⟩⟩ := by decide +kernel
  have e5 : siteAt 8 = some ⟨8, [0x41, 0x57], ⟨.push .q (.reg .r15), 2⟩⟩ := by decide +kernel
  have live := entry.running
  obtain ⟨p0, i0, c0, s0⟩ := pushAt (depth := 0) entry e0 (initialFrame start) live (by simpa using entry.pc)
    (by simp) (by decide)
  obtain ⟨p1, i1, c1, s1⟩ := pushAt (depth := 1) entry e1 i0 live c0 s0 (by decide)
  obtain ⟨p2, i2, c2, s2⟩ := pushAt (depth := 2) entry e2 i1 live c1 s1 (by decide)
  obtain ⟨p3, i3, c3, s3⟩ := pushAt (depth := 3) entry e3 i2 live c2 s2 (by decide)
  obtain ⟨p4, i4, c4, s4⟩ := pushAt (depth := 4) entry e4 i3 live c3 s3 (by decide)
  obtain ⟨p5, i5, c5, s5⟩ := pushAt (depth := 5) entry e5 i4 live c4 s4 (by decide)
  refine ⟨?_, i5, c5, s5⟩
  have traced := p0.append (p1.append (p2.append (p3.append (p4.append p5))))
  have below (n : Nat) : start.cpu.regs.rsp - BitVec.ofNat 64 n - 8#64 = start.cpu.regs.rsp - BitVec.ofNat 64 (n + 8) := by
    rw [← BitVec.ofNat_add_ofNat]
    bv_omega
  simpa [savedBank, saveTrace, wrapperAccesses, instructionAccesses, Snappy.ReadLength.X86_64.instrAccesses,
    entry.pc, c0, c1, c2, c3, c4, s0, s1, s2, s3, s4, below] using traced

end Snappy.FrameUncompress.X86_64

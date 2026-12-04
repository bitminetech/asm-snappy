import SnappyProofs.FrameCompress.X86_64RegisterOps
import SnappyProofs.CompressBlock.X86_64Return

namespace Snappy.FrameCompress.X86_64

open X86
open Snappy.CompressBlock.X86_64 (popState pop_eval returnState return_eval)
open Snappy.ReadLength.X86_64 (Access)

def restoreTrace (base frame : Val) : List (List Access) :=
  [[⟨.fetch, base + 463#64, 4⟩],
    [⟨.fetch, base + 467#64, 2⟩, ⟨.read, frame + 40#64, 8⟩],
    [⟨.fetch, base + 469#64, 2⟩, ⟨.read, frame + 48#64, 8⟩],
    [⟨.fetch, base + 471#64, 2⟩, ⟨.read, frame + 56#64, 8⟩],
    [⟨.fetch, base + 473#64, 2⟩, ⟨.read, frame + 64#64, 8⟩],
    [⟨.fetch, base + 475#64, 1⟩, ⟨.read, frame + 72#64, 8⟩],
    [⟨.fetch, base + 476#64, 1⟩, ⟨.read, frame + 80#64, 8⟩],
    [⟨.fetch, base + 477#64, 1⟩, ⟨.read, frame + 88#64, 8⟩]]

def releaseStack (s : Cpu) : Cpu :=
  binaryResult s .rsp (s.regs.rsp + 40#64) (Flags.add .q s.regs.rsp 40#64 s.flags) 4

set_option linter.unusedSimpArgs false in
private theorem release_eval (s : Cpu) (live : s.ms = none) :
    step ⟨.bin .add .q (.reg .rsp) (.imm 40#64), 4⟩ s = releaseStack s := by
  simp [step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.getReg,
    Cpu.writeOperand, Cpu.setReg, Cpu.setRip, Cpu.setFlags, Flags.addResult,
    Value.trunc_q, Value.writeView, releaseStack, binaryResult, assign, Regs.get]

private theorem replay_pop_at {base : Val} {before : Cpu} {offset len : Nat} {bytes : List UInt8}
    (reg : GPR) (encoded : siteAt offset = some ⟨offset, bytes, ⟨.pop .q (.reg reg), len⟩⟩)
    (image : ImageLoaded base before.mem) (site : before.rip = base + BitVec.ofNat 64 offset)
    (live : before.ms = none) :
    LocalPath base before (popState before reg len) [observes ⟨offset, bytes, ⟨.pop .q (.reg reg), len⟩⟩ before] :=
  LocalPath.atInstruction encoded image site live (pop_eval before reg len live) live

structure Restored (before after : Cpu) : Prop where
  pc : after.rip = before.mem.readSize .q (before.regs.rsp + 88#64)
  stack : after.regs.rsp = before.regs.rsp + 96#64
  live : after.ms = none
  memory : after.mem = before.mem
  status : after.regs.rax = before.regs.rax
  r15 : after.regs.r15 = before.mem.readSize .q (before.regs.rsp + 40#64)
  r14 : after.regs.r14 = before.mem.readSize .q (before.regs.rsp + 48#64)
  r13 : after.regs.r13 = before.mem.readSize .q (before.regs.rsp + 56#64)
  r12 : after.regs.r12 = before.mem.readSize .q (before.regs.rsp + 64#64)
  rbp : after.regs.rbp = before.mem.readSize .q (before.regs.rsp + 72#64)
  rbx : after.regs.rbx = before.mem.readSize .q (before.regs.rsp + 80#64)

set_option maxRecDepth 32768 in
private theorem release_at {base : Val} {s : Cpu} (image : ImageLoaded base s.mem)
    (pc : s.rip = base + 463#64) (live : s.ms = none) :
    ∃ t, LocalPath base s t [[⟨.fetch, base + 463#64, 4⟩]] ∧ t.rip = base + 467#64 ∧
      t.regs = s.regs.set .rsp (s.regs.rsp + 40#64) ∧ t.mem = s.mem ∧ t.ms = none := by
  let t := releaseStack s
  have encoded : siteAt 463 = some ⟨463, [0x48,0x83,0xc4,0x28], ⟨.bin .add .q (.reg .rsp) (.imm 40), 4⟩⟩ := by decide +kernel
  have actual := LocalPath.atInstruction (before := s) (after := t) encoded image pc live (release_eval s live) live
  refine ⟨t, ?_, ?_, rfl, rfl, live⟩
  · simpa [observes, Snappy.ReadLength.X86_64.instrAccesses, pc] using actual
  · change s.rip + 4#64 = _
    rw [pc, BitVec.add_assoc]
    rfl

private theorem pop_at {base : Val} {s : Cpu} {offset len : Nat} {bytes : List UInt8}
    (reg : GPR) (encoded : siteAt offset = some ⟨offset, bytes, ⟨.pop .q (.reg reg), len⟩⟩)
    (image : ImageLoaded base s.mem) (site : s.rip = base + BitVec.ofNat 64 offset)
    (live : s.ms = none) :
    ∃ t, LocalPath base s t [[⟨.fetch, base + BitVec.ofNat 64 offset, bytes.length⟩,
      ⟨.read, s.regs.rsp, 8⟩]] ∧ t.rip = base + BitVec.ofNat 64 (offset + len) ∧
      t.regs = (s.regs.set .rsp (s.regs.rsp + 8#64)).set reg (s.mem.readSize .q s.regs.rsp) ∧
      t.mem = s.mem ∧ t.ms = none := by
  have actual := replay_pop_at reg encoded image site live
  refine ⟨popState s reg len, ?_, ?_, rfl, rfl, live⟩
  · simpa [observes, Snappy.ReadLength.X86_64.instrAccesses, site] using actual
  · change s.rip + BitVec.ofNat 64 len = _
    rw [site, BitVec.add_assoc, BitVec.ofNat_add_ofNat]

set_option maxRecDepth 32768 in
private theorem ret_at {base : Val} {s : Cpu} (image : ImageLoaded base s.mem)
    (pc : s.rip = base + 477#64) (live : s.ms = none)
    (target : canonical (s.mem.readSize .q s.regs.rsp) = true) :
    ∃ t, LocalPath base s t [[⟨.fetch, base + 477#64, 1⟩, ⟨.read, s.regs.rsp, 8⟩]] ∧
      t.rip = s.mem.readSize .q s.regs.rsp ∧
      t.regs = s.regs.set .rsp (s.regs.rsp + 8#64) ∧ t.mem = s.mem ∧ t.ms = none := by
  have encoded : siteAt 477 = some ⟨477, [0xc3], ⟨.ret, 1⟩⟩ := by decide +kernel
  have actual := LocalPath.atInstruction (before := s) (after := returnState s) encoded image pc live
    (return_eval s 1 live target) live
  exact ⟨returnState s, by
    simpa [observes, Snappy.ReadLength.X86_64.instrAccesses, pc] using actual, rfl, rfl, rfl, live⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
theorem replay_epilogue {base : Val} {s : Cpu} (image : ImageLoaded base s.mem)
    (pc : s.rip = base + 463#64) (live : s.ms = none)
    (target : canonical (s.mem.readSize .q (s.regs.rsp + 88#64)) = true) :
    ∃ finish, LocalPath base s finish (restoreTrace base s.regs.rsp) ∧ Restored s finish := by
  obtain ⟨a, p0, pcA, regA, memA, liveA⟩ := release_at image pc live
  have outA := memA
  have spA : a.regs.rsp = s.regs.rsp + 40#64 := by rw [regA]; rfl
  have siteB : siteAt 467 = some ⟨467, [0x41,0x5f], ⟨.pop .q (.reg .r15), 2⟩⟩ := by decide +kernel
  obtain ⟨b, p1, pcB, regB, memB, liveB⟩ := pop_at .r15 siteB (outA.symm ▸ image) pcA liveA
  have outB : b.mem = s.mem := memB.trans outA
  have spB : b.regs.rsp = s.regs.rsp + 48#64 := by
    rw [regB]
    change a.regs.rsp + 8#64 = _
    rw [spA, BitVec.add_assoc]
    rfl
  have siteC : siteAt 469 = some ⟨469, [0x41,0x5e], ⟨.pop .q (.reg .r14), 2⟩⟩ := by decide +kernel
  obtain ⟨c, p2, pcC, regC, memC, liveC⟩ := pop_at .r14 siteC (outB.symm ▸ image) pcB liveB
  have outC : c.mem = s.mem := memC.trans outB
  have spC : c.regs.rsp = s.regs.rsp + 56#64 := by
    rw [regC]
    change b.regs.rsp + 8#64 = _
    rw [spB, BitVec.add_assoc]
    rfl
  have siteD : siteAt 471 = some ⟨471, [0x41,0x5d], ⟨.pop .q (.reg .r13), 2⟩⟩ := by decide +kernel
  obtain ⟨d, p3, pcD, regD, memD, liveD⟩ := pop_at .r13 siteD (outC.symm ▸ image) pcC liveC
  have outD : d.mem = s.mem := memD.trans outC
  have spD : d.regs.rsp = s.regs.rsp + 64#64 := by
    rw [regD]
    change c.regs.rsp + 8#64 = _
    rw [spC, BitVec.add_assoc]
    rfl
  have siteE : siteAt 473 = some ⟨473, [0x41,0x5c], ⟨.pop .q (.reg .r12), 2⟩⟩ := by decide +kernel
  obtain ⟨e, p4, pcE, regE, memE, liveE⟩ := pop_at .r12 siteE (outD.symm ▸ image) pcD liveD
  have outE : e.mem = s.mem := memE.trans outD
  have spE : e.regs.rsp = s.regs.rsp + 72#64 := by
    rw [regE]
    change d.regs.rsp + 8#64 = _
    rw [spD, BitVec.add_assoc]
    rfl
  have siteF : siteAt 475 = some ⟨475, [0x5d], ⟨.pop .q (.reg .rbp), 1⟩⟩ := by decide +kernel
  obtain ⟨f, p5, pcF, regF, memF, liveF⟩ := pop_at .rbp siteF (outE.symm ▸ image) pcE liveE
  have outF : f.mem = s.mem := memF.trans outE
  have spF : f.regs.rsp = s.regs.rsp + 80#64 := by
    rw [regF]
    change e.regs.rsp + 8#64 = _
    rw [spE, BitVec.add_assoc]
    rfl
  have siteG : siteAt 476 = some ⟨476, [0x5b], ⟨.pop .q (.reg .rbx), 1⟩⟩ := by decide +kernel
  obtain ⟨g, p6, pcG, regG, memG, liveG⟩ := pop_at .rbx siteG (outF.symm ▸ image) pcF liveF
  have outG : g.mem = s.mem := memG.trans outF
  have spG : g.regs.rsp = s.regs.rsp + 88#64 := by
    rw [regG]
    change f.regs.rsp + 8#64 = _
    rw [spF, BitVec.add_assoc]
    rfl
  have canonicalG : canonical (g.mem.readSize .q g.regs.rsp) = true := by
    simp only [outG, spG]
    exact target
  obtain ⟨finish, p7, donePC, regs, memory, running⟩ := ret_at (outG.symm ▸ image) pcG liveG canonicalG
  refine ⟨finish, ?_, ⟨?_, ?_, running, memory.trans outG, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · simp only [spA] at p1
    simp only [spB] at p2
    simp only [spC] at p3
    simp only [spD] at p4
    simp only [spE] at p5
    simp only [spF] at p6
    simp only [spG] at p7
    exact p0.append (p1.append (p2.append (p3.append (p4.append (p5.append (p6.append p7))))))
  · rw [donePC, outG, spG]
  · rw [regs]
    change g.regs.rsp + 8#64 = _
    rw [spG, BitVec.add_assoc]
    rfl
  · simp only [regs, regG, regF, regE, regD, regC, regB, regA, Regs.set]
  · simp only [regs, regG, regF, regE, regD, regC, regB, Regs.set, outA, spA]
  · simp only [regs, regG, regF, regE, regD, regC, Regs.set, outB, spB]
  · simp only [regs, regG, regF, regE, regD, Regs.set, outC, spC]
  · simp only [regs, regG, regF, regE, Regs.set, outD, spD]
  · simp only [regs, regG, regF, Regs.set, outE, spE]
  · simp only [regs, regG, Regs.set, outF, spF]

end Snappy.FrameCompress.X86_64

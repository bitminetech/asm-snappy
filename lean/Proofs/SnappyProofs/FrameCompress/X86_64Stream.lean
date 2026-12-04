import SnappyProofs.FrameCompress.X86_64RegisterOps

namespace Snappy.FrameCompress.X86_64

open X86
open Snappy.CompressBlock.X86_64 (ContainsByte)
open Snappy.ReadLength.X86_64 (Access)

def streamTrace (base output : Val) : List (List Access) :=
  [[⟨.fetch, base + 85#64, 4⟩], [⟨.fetch, base + 89#64, 10⟩],
    [⟨.fetch, base + 99#64, 4⟩, ⟨.write, output + 24#64, 8⟩],
    [⟨.fetch, base + 103#64, 6⟩, ⟨.write, output + 32#64, 2⟩],
    [⟨.fetch, base + 109#64, 4⟩], [⟨.fetch, base + 113#64, 3⟩]]

def identifierMemory (s : Cpu) : Mem :=
  (s.mem.writeSize .q (s.regs.r14 + 24#64) 0x50614e73000006ff#64).writeSize
    .w (s.regs.r14 + 32#64) 0x5970#64

set_option linter.unusedSimpArgs false in
theorem store_imm (s : Cpu) (size : Size) (dest : GPR) (disp value : Val) (length : Nat)
    (live : s.ms = none) :
    step ⟨.mov size (.mem {base := some dest, disp}) (.imm value), length⟩ s =
      storeWord s size (s.regs.get dest + disp) (Value.trunc size value) length := by
  simp [step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.getReg,
    Cpu.writeOperand, Cpu.writeMem, Cpu.setRip, Ea.addr, Ea.offset, storeWord]

set_option linter.unusedSimpArgs false in
theorem add_immediate (s : Cpu) (r : GPR) (value : Val) (len : Nat) (live : s.ms = none) :
    step ⟨.bin .add .q (.reg r) (.imm value), len⟩ s =
      binaryResult s r (s.regs.get r + value) (Flags.add .q (s.regs.get r) value s.flags) len := by
  simp [step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.getReg,
    Cpu.writeOperand, Cpu.setReg, Cpu.setRip, Cpu.setFlags, Flags.addResult, Value.trunc_q, Value.writeView,
    binaryResult, assign]

set_option linter.unusedSimpArgs false in
theorem xor_self (s : Cpu) (dest : GPR) (width : Nat) (live : s.ms = none) :
    let result := step ⟨.bin .xor .d (.reg dest) (.reg dest), width⟩ s
    result.regs = s.regs.set dest 0#64 ∧ result.rip = s.rip + BitVec.ofNat 64 width ∧
      result.mem = s.mem ∧ result.ms = none := by
  simp [step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem, Cpu.getReg, Cpu.setRip, Cpu.setFlags,
    Cpu.readOperand, Cpu.writeOperand, Cpu.setReg, Value.trunc, Value.writeView, Cpu.undefBit]

structure Started (base : Val) (before after : Cpu) : Prop where
  pc : after.rip = base + 116#64
  live : after.ms = none
  mem : after.mem = identifierMemory before
  regs : after.regs = (((before.regs.set .rax 0x50614e73000006ff#64).set
      .rbp (before.regs.r14 + 34#64)).set .r15 0#64)
  image : ImageLoaded base after.mem

set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
theorem replay_identifier {base : Val} {s : Cpu} (image : ImageLoaded base s.mem)
    (pc : s.rip = base + 85#64) (live : s.ms = none)
    (firstAway : ∀ i < 478, ¬ContainsByte (s.regs.r14 + 24#64) 8 (base + BitVec.ofNat 64 i))
    (secondAway : ∀ i < 478, ¬ContainsByte (s.regs.r14 + 32#64) 2 (base + BitVec.ofNat 64 i)) :
    ∃ finish, LocalPath base s finish (streamTrace base s.regs.r14) ∧ Started base s finish := by
  let a := moveWord s .rbp (s.regs.r14 + 24#64) 4
  let b := moveWord a .rax 0x50614e73000006ff#64 10
  let c := storeWord b .q (s.regs.r14 + 24#64) 0x50614e73000006ff#64 4
  let d := storeWord c .w (s.regs.r14 + 32#64) 0x5970#64 6
  let e := binaryResult d .rbp (d.regs.rbp + 10#64) (Flags.add .q d.regs.rbp 10#64 d.flags) 4
  generalize xorStep : step ⟨.bin .xor .d (.reg .r15) (.reg .r15), 3⟩ e = finish
  have idea := xor_self e .r15 3 live
  dsimp only at idea
  rw [xorStep] at idea
  obtain ⟨regsF, pcF, memF, liveF⟩ := idea
  have pcA : a.rip = base + 89#64 := by
    simp only [a, moveWord, assign_rip, pc, BitVec.add_assoc]
    rfl
  have pcB : b.rip = base + 99#64 := by
    simp only [b, moveWord, assign_rip, pcA, BitVec.add_assoc]
    rfl
  have pcC : c.rip = base + 103#64 := by
    simp only [c, storeWord, pcB, BitVec.add_assoc]
    rfl
  have pcD : d.rip = base + 109#64 := by
    simp only [d, storeWord, pcC, BitVec.add_assoc]
    rfl
  have pcE : e.rip = base + 113#64 := by
    simp only [e, binaryResult, assign, pcD, BitVec.add_assoc]
    rfl
  have aSite : siteAt 85 = some ⟨85, [0x49, 0x8d, 0x6e, 0x18], ⟨.lea .q .rbp {base := some .r14, disp := 24#64}, 4⟩⟩ := by decide +kernel
  have bSite : siteAt 89 = some ⟨89, [0x48, 0xb8, 0xff, 0x06, 0, 0, 0x73, 0x4e, 0x61, 0x50],
    ⟨.mov .q (.reg .rax) (.imm 0x50614e73000006ff#64), 10⟩⟩ := by decide +kernel
  have cSite : siteAt 99 = some ⟨99, [0x48, 0x89, 0x45, 0], ⟨.mov .q (.mem {base := some .rbp, disp := 0#64}) (.reg .rax), 4⟩⟩ := by decide +kernel
  have dSite : siteAt 103 = some ⟨103, [0x66, 0xc7, 0x45, 8, 0x70, 0x59], ⟨.mov .w (.mem {base := some .rbp, disp := 8#64}) (.imm 0x5970#64), 6⟩⟩ := by decide +kernel
  have eSite : siteAt 109 = some ⟨109, [0x48, 0x83, 0xc5, 0x0a], ⟨.bin .add .q (.reg .rbp) (.imm 10#64), 4⟩⟩ := by decide +kernel
  have fSite : siteAt 113 = some ⟨113, [0x45, 0x31, 0xff], ⟨.bin .xor .d (.reg .r15) (.reg .r15), 3⟩⟩ := by decide +kernel
  have head : b.regs.rbp = s.regs.r14 + 24#64 := by simp only [b, a, moveWord, assign, Regs.set]
  have tail : c.regs.rbp + 8#64 = s.regs.r14 + 32#64 := by
    change b.regs.rbp + 8#64 = _
    rw [head, BitVec.add_assoc]; rfl
  have cImage : ImageLoaded base c.mem := ImageLoaded.after_store (size := .q) image firstAway
  have dImage : ImageLoaded base d.mem := ImageLoaded.after_store (size := .w) cImage secondAway
  have first := LocalPath.atInstruction (before := s) (after := a) aSite image pc live (by
    rw [lea_word _ _ _ _ live rfl]
    simp [a, Ea.offset, Regs.get]) live
  have second := LocalPath.atInstruction (before := a) (after := b) bSite image pcA live (move_immediate a .rax 0x50614e73000006ff#64 10 live) live
  have third := LocalPath.atInstruction (before := b) (after := c) cSite image pcB live (by
    rw [store_q b .rbp .rax 0#64 4 live]
    simp only [Regs.get, BitVec.add_zero, head, c]
    rfl) live
  have fourth := LocalPath.atInstruction (before := c) (after := d) dSite cImage pcC live (by
    rw [store_imm c .w .rbp 8#64 0x5970#64 6 live]
    simp only [Regs.get, tail, d]
    rfl) live
  have fifth := LocalPath.atInstruction (before := d) (after := e) eSite dImage pcD live (add_immediate d .rbp 10#64 4 live) live
  have sixth := LocalPath.atInstruction (before := e) (after := finish) fSite dImage pcE live xorStep liveF
  refine ⟨finish, ?_, ⟨?_, liveF, memF, ?_, memF.symm ▸ dImage⟩⟩
  · have cPointer : c.regs.rbp = b.regs.rbp := rfl
    simpa [streamTrace, observes, Snappy.ReadLength.X86_64.instrAccesses, pc, pcA, pcB, pcC, pcD, pcE,
      Ea.addr, Ea.offset, Regs.get, cPointer, head, BitVec.add_assoc] using
      first.append (second.append (third.append (fourth.append (fifth.append sixth))))
  · rw [pcF, pcE, BitVec.add_assoc]; rfl
  · rw [regsF]
    simp [e, d, c, b, a, binaryResult, storeWord, moveWord, assign, Regs.set, BitVec.add_assoc]

end Snappy.FrameCompress.X86_64

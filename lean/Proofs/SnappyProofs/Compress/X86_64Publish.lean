import SnappyProofs.Compress.X86_64Preamble
import SnappyProofs.Compress.X86_64Refuse

namespace Snappy.Compress.X86_64

open X86
open Snappy.CompressBlock.X86_64 (ContainsByte Access Site readOperandAccess loadWord load_eval)

def publishTrace (base target stack : Val) : List Access :=
  [.fetch (base + 209) 4, .read stack 8, .retire (base + 213),
   .fetch (base + 213) 3, .retire (base + 216), .fetch (base + 216) 4, .retire (base + 220),
   .fetch (base + 220) 8, .write (target + 8) 8, .retire (base + 228),
   .fetch (base + 228) 4, .write (target + 16) 8, .retire (base + 232),
   .fetch (base + 232) 2, .retire (base + 234), .fetch (base + 234) 2, .retire (base + 248)]

def publishedLength (s : Cpu) : Val := s.mem.readSize .q s.regs.rsp - s.regs.r14 - 24#64

def publishedMemory (s : Cpu) : Mem :=
  (s.mem.writeSize .q (s.regs.r14 + 8#64) 24#64).writeSize
    .q (s.regs.r14 + 16#64) (publishedLength s)

structure Published (base : Val) (before after : Cpu) : Prop where
  pc : after.rip = base + 248#64
  live : after.ms = none
  mem : after.mem = publishedMemory before
  regs : after.regs = before.regs.set .rax 0#64
  image : ImageLoaded base after.mem

set_option linter.unusedSimpArgs false in
theorem store_imm (s : Cpu) (size : Size) (dest : GPR) (disp value : Val) (length : Nat)
    (live : s.ms = none) :
    step ⟨.mov size (.mem {base := some dest, disp}) (.imm value), length⟩ s =
      storeWord s size (s.regs.get dest + disp) (Value.trunc size value) length := by
  simp [step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.getReg,
    Cpu.writeOperand, Cpu.writeMem, Cpu.setRip, Ea.addr, Ea.offset, storeWord]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 2400000 in
theorem replay_publish {base : Val} {s : Cpu} (image : ImageLoaded base s.mem)
    (pc : s.rip = base + 209#64) (live : s.ms = none) (target : canonical (base + 248#64) = true)
    (offsetAway : ∀ i < 263, ¬ContainsByte (s.regs.r14 + 8#64) 8 (base + BitVec.ofNat 64 i))
    (countAway : ∀ i < 263, ¬ContainsByte (s.regs.r14 + 16#64) 8 (base + BitVec.ofNat 64 i)) :
    ∃ finish, Path base s finish 7 (publishTrace base s.regs.r14 s.regs.rsp) ∧ Published base s finish := by
  let a := loadWord s .rax .rsp 0#64 4
  let b := subRegister a .rax .r14 3
  let c := subWord b .rax 24#64 4
  let d := storeWord c .q (s.regs.r14 + 8#64) 24#64 8
  let e := storeWord d .q (s.regs.r14 + 16#64) (publishedLength s) 4
  let f := zeroDword e .rax 2
  let finish := f.setRip (base + 248#64)
  have pcA : a.rip = base + 213#64 := by
    simp only [a, loadWord, pc, BitVec.add_assoc]
    rfl
  have pcB : b.rip = base + 216#64 := by
    simp only [b, subRegister, binaryResult, assign_rip, pcA, BitVec.add_assoc]
    rfl
  have pcC : c.rip = base + 220#64 := by
    simp only [c, subWord, assign_rip, pcB, BitVec.add_assoc]
    rfl
  have pcD : d.rip = base + 228#64 := by
    simp only [d, storeWord, pcC, BitVec.add_assoc]
    rfl
  have pcE : e.rip = base + 232#64 := by
    simp only [e, storeWord, pcD, BitVec.add_assoc]
    rfl
  have atF : f.rip = base + 234#64 := by
    change e.rip + 2#64 = _
    rw [pcE, BitVec.add_assoc]
    rfl
  have aSite : siteAt 209 = some ⟨209, [0x48,0x8b,0x04,0x24], ⟨.mov .q (.reg .rax) (.mem {base := some .rsp}), 4⟩⟩ := by decide +kernel
  have bSite : siteAt 213 = some ⟨213, [0x4c,0x29,0xf0], ⟨.bin .sub .q (.reg .rax) (.reg .r14), 3⟩⟩ := by decide +kernel
  have cSite : siteAt 216 = some ⟨216, [0x48,0x83,0xe8,0x18], ⟨.bin .sub .q (.reg .rax) (.imm 24), 4⟩⟩ := by decide +kernel
  have dSite : siteAt 220 = some ⟨220, [0x49,0xc7,0x46,8,24,0,0,0],
    ⟨.mov .q (.mem {base := some .r14, disp := 8#64}) (.imm 24#64), 8⟩⟩ := by decide +kernel
  have eSite : siteAt 228 = some ⟨228, [0x49,0x89,0x46,16],
    ⟨.mov .q (.mem {base := some .r14, disp := 16#64}) (.reg .rax), 4⟩⟩ := by decide +kernel
  have fSite : siteAt 232 = some ⟨232, [0x31,0xc0], ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩⟩ := by decide +kernel
  have gSite : siteAt 234 = some ⟨234, [0xeb,12], ⟨.jmp (.rel 12), 2⟩⟩ := by decide +kernel
  have dImage : ImageLoaded base d.mem := ImageLoaded.after_store (size := .q) image offsetAway
  have eImage : ImageLoaded base e.mem := ImageLoaded.after_store (size := .q) dImage countAway
  have fImage : ImageLoaded base f.mem := eImage
  have first := Path.atInstruction (before := s) (after := a) aSite image pc live (load_eval s .rax .rsp 0#64 4 live) live
  have second := Path.atInstruction (before := a) (after := b) bSite image pcA live (subtract_register a .rax .r14 3 live) live
  have third := Path.atInstruction (before := b) (after := c) cSite image pcB live (sub_immediate b .rax 24 4 live) live
  have cTarget : c.regs.r14 = s.regs.r14 := rfl
  have dTarget : d.regs.r14 = s.regs.r14 := rfl
  have dLength : d.regs.rax = publishedLength s := by
    simp only [d, c, b, a, storeWord, subWord, subRegister, binaryResult, assign, loadWord,
      Regs.get, Regs.set, publishedLength, BitVec.add_zero]
  have fourth := Path.atInstruction (before := c) (after := d) dSite image pcC live (by
    simpa only [Regs.get, Value.trunc_q, cTarget, d] using store_imm c .q .r14 8#64 24#64 8 live) live
  have fifth := Path.atInstruction (before := d) (after := e) eSite dImage pcD live (by
    simpa only [Regs.get, dTarget, dLength, e] using store_q d .r14 .rax 16#64 4 live) live
  have sixth := Path.atInstruction (before := e) (after := f) fSite eImage pcE live (zero_dword e .rax 2 live) live
  have next : f.rip + 2#64 + 12#64 = base + 248#64 := by rw [atF]; bv_omega
  have seventh := Path.atInstruction (before := f) (after := finish) gSite fImage atF live (by
    have eval := direct_jump f 12#64 2 live (by
      change canonical (f.rip + 2#64 + 12#64) = true
      rw [next]
      exact target)
    rw [show f.rip + BitVec.ofNat 64 2 + 12#64 = base + 248#64 from next] at eval
    exact eval) live
  refine ⟨finish, ?_, ⟨rfl, live, rfl, ?_, fImage⟩⟩
  · simpa [publishTrace, wrapperObservation, Site.observation, Site.dataAccesses, readOperandAccess, Ea.addr, Ea.offset,
      pc, pcA, pcB, pcC, pcD, pcE, atF, finish, Cpu.setRip, cTarget, dTarget, Regs.get] using
      first.append (second.append (third.append (fourth.append (fifth.append (sixth.append seventh)))))
  · change f.regs = _
    simp only [f, zeroDword, Cpu.undefBit, e, d, c, b, a, storeWord, subWord, subRegister, loadWord, binaryResult, assign, Regs.set]

end Snappy.Compress.X86_64

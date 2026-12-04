import SnappyProofs.FrameCompress.X86_64Stream

namespace Snappy.FrameCompress.X86_64

open X86
open Snappy.CompressBlock.X86_64 (ContainsByte)
open Snappy.ReadLength.X86_64 (Access)

def publishTrace (base target : Val) : List (List Access) :=
  [[⟨.fetch, base + 432#64, 3⟩], [⟨.fetch, base + 435#64, 3⟩],
    [⟨.fetch, base + 438#64, 4⟩], [⟨.fetch, base + 442#64, 8⟩, ⟨.write, target + 8#64, 8⟩],
    [⟨.fetch, base + 450#64, 4⟩, ⟨.write, target + 16#64, 8⟩],
    [⟨.fetch, base + 454#64, 2⟩], [⟨.fetch, base + 456#64, 2⟩]]

def publishedLength (s : Cpu) : Val := s.regs.rbp - s.regs.r14 - 24#64

def publishedMemory (s : Cpu) : Mem :=
  (s.mem.writeSize .q (s.regs.r14 + 8#64) 24#64).writeSize
    .q (s.regs.r14 + 16#64) (publishedLength s)

structure Published (base : Val) (before after : Cpu) : Prop where
  pc : after.rip = base + 463#64
  live : after.ms = none
  mem : after.mem = publishedMemory before
  regs : after.regs = before.regs.set .rax 0#64
  image : ImageLoaded base after.mem

set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
theorem replay_publish {base : Val} {s : Cpu} (image : ImageLoaded base s.mem)
    (pc : s.rip = base + 432#64) (live : s.ms = none) (target : canonical (base + 463#64) = true)
    (offsetAway : ∀ i < 478, ¬ContainsByte (s.regs.r14 + 8#64) 8 (base + BitVec.ofNat 64 i))
    (countAway : ∀ i < 478, ¬ContainsByte (s.regs.r14 + 16#64) 8 (base + BitVec.ofNat 64 i)) :
    ∃ finish, LocalPath base s finish (publishTrace base s.regs.r14) ∧ Published base s finish := by
  let a := moveWord s .rax s.regs.rbp 3
  let b := subRegister a .rax .r14 3
  let c := subWord b .rax 24#64 4
  let d := storeWord c .q (s.regs.r14 + 8#64) 24#64 8
  let e := storeWord d .q (s.regs.r14 + 16#64) (publishedLength s) 4
  generalize xorStep : step ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩ e = f
  have idea := xor_self e .rax 2 live
  dsimp only at idea
  rw [xorStep] at idea
  obtain ⟨regsF, pcF, memF, liveF⟩ := idea
  let finish := f.setRip (base + 463#64)
  have pcA : a.rip = base + 435#64 := by
    simp only [a, moveWord, assign_rip, pc, BitVec.add_assoc]
    rfl
  have pcB : b.rip = base + 438#64 := by
    simp only [b, subRegister, binaryResult, assign_rip, pcA, BitVec.add_assoc]
    rfl
  have pcC : c.rip = base + 442#64 := by
    simp only [c, subWord, assign_rip, pcB, BitVec.add_assoc]
    rfl
  have pcD : d.rip = base + 450#64 := by
    simp only [d, storeWord, pcC, BitVec.add_assoc]
    rfl
  have pcE : e.rip = base + 454#64 := by
    simp only [e, storeWord, pcD, BitVec.add_assoc]
    rfl
  have atF : f.rip = base + 456#64 := by
    rw [pcF, pcE, BitVec.add_assoc]
    rfl
  have aSite : siteAt 432 = some ⟨432, [0x48,0x89,0xe8], ⟨.mov .q (.reg .rax) (.reg .rbp), 3⟩⟩ := by decide +kernel
  have bSite : siteAt 435 = some ⟨435, [0x4c,0x29,0xf0], ⟨.bin .sub .q (.reg .rax) (.reg .r14), 3⟩⟩ := by decide +kernel
  have cSite : siteAt 438 = some ⟨438, [0x48,0x83,0xe8,0x18], ⟨.bin .sub .q (.reg .rax) (.imm 24), 4⟩⟩ := by decide +kernel
  have dSite : siteAt 442 = some ⟨442, [0x49,0xc7,0x46,8,24,0,0,0],
    ⟨.mov .q (.mem {base := some .r14, disp := 8#64}) (.imm 24), 8⟩⟩ := by decide +kernel
  have eSite : siteAt 450 = some ⟨450, [0x49,0x89,0x46,16],
    ⟨.mov .q (.mem {base := some .r14, disp := 16#64}) (.reg .rax), 4⟩⟩ := by decide +kernel
  have fSite : siteAt 454 = some ⟨454, [0x31,0xc0], ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩⟩ := by decide +kernel
  have gSite : siteAt 456 = some ⟨456, [0xeb,5], ⟨.jmp (.rel 5), 2⟩⟩ := by decide +kernel
  have dImage : ImageLoaded base d.mem := ImageLoaded.after_store (size := .q) image offsetAway
  have eImage : ImageLoaded base e.mem := ImageLoaded.after_store (size := .q) dImage countAway
  have fImage : ImageLoaded base f.mem := memF.symm ▸ eImage
  have first := LocalPath.atInstruction (before := s) (after := a) aSite image pc live (move_register s .rax .rbp 3 live) live
  have second := LocalPath.atInstruction (before := a) (after := b) bSite image pcA live (subtract_register a .rax .r14 3 live) live
  have third := LocalPath.atInstruction (before := b) (after := c) cSite image pcB live (sub_immediate b .rax 24 4 live) live
  have fourth := LocalPath.atInstruction (before := c) (after := d) dSite image pcC live (by
    exact store_imm c .q .r14 8 24 8 live) live
  have fifth := LocalPath.atInstruction (before := d) (after := e) eSite dImage pcD live (by
    exact store_q d .r14 .rax 16 4 live) live
  have sixth := LocalPath.atInstruction (before := e) (after := f) fSite eImage pcE live xorStep liveF
  have next : f.rip + 2#64 + 5#64 = base + 463#64 := by rw [atF]; bv_omega
  have seventh := LocalPath.atInstruction (before := f) (after := finish) gSite fImage atF liveF (by
    rw [direct_jump _ _ _ liveF (next ▸ target)]
    simpa [finish] using congrArg f.setRip next) liveF
  refine ⟨finish, ?_, ⟨rfl, liveF, memF, ?_, fImage⟩⟩
  · simpa [publishTrace, observes, Snappy.ReadLength.X86_64.instrAccesses, Ea.addr, Ea.offset,
      pc, pcA, pcB, pcC, pcD, pcE, atF, a, b, c, d, moveWord, subRegister,
      subWord, binaryResult, storeWord, assign, Regs.get, Regs.set, BitVec.add_assoc] using
      first.append (second.append (third.append (fourth.append (fifth.append (sixth.append seventh)))))
  · change f.regs = _
    rw [regsF]
    simp only [e, d, c, b, a, storeWord, subWord, subRegister, moveWord, binaryResult, assign, Regs.set]

end Snappy.FrameCompress.X86_64

import SnappyProofs.FrameCompress.X86_64Bounds
import SnappyProofs.FrameCompress.X86_64RegisterOps
import SnappyProofs.CompressBlock.X86_64TagArithmetic

namespace Snappy.FrameCompress.X86_64

open X86
open Snappy.CompressBlock.X86_64 (loadWord load_eval wordShift shiftRight_tag)
open Snappy.ReadLength.X86_64 (Access)

def outputGateTrace (base header : Val) (small : Bool) : List (List Access) :=
  [ [⟨.fetch, base + 46#64, 8⟩], [⟨.fetch, base + 54#64, 4⟩],
    [⟨.fetch, base + 58#64, 5⟩], [⟨.fetch, base + 63#64, 3⟩, ⟨.read, header, 8⟩],
    [⟨.fetch, base + 66#64, 4⟩], [⟨.fetch, base + 70#64, 6⟩] ] ++
  if small then [] else [[⟨.fetch, base + 76#64, 3⟩], [⟨.fetch, base + 79#64, 6⟩]]

private theorem load_rip (s : Cpu) (destination base : GPR) (offset : Val) (len : Nat) :
    (loadWord s destination base offset len).rip = s.rip + BitVec.ofNat 64 len := rfl

private theorem load_mem (s : Cpu) (destination base : GPR) (offset : Val) (len : Nat) :
    (loadWord s destination base offset len).mem = s.mem := rfl

private theorem load_live (s : Cpu) (destination base : GPR) (offset : Val) (len : Nat) :
    (loadWord s destination base offset len).ms = s.ms := rfl

structure OutputGate (base : Val) (before after : Cpu) : Prop where
  pc : after.rip = (if (before.mem.readSize .q before.regs.r14).toNat <
      24 + (needed before.regs.r12).toNat then rejectedAt base else base + 85#64)
  memory : after.mem = before.mem
  live : after.ms = none
  kept : ∀ reg : GPR, reg ≠ .rax → reg ≠ .rcx → after.regs.get reg = before.regs.get reg

set_option maxRecDepth 32768 in
set_option maxHeartbeats 18000000 in
theorem replay_output_gate {base : Val} {s : Cpu} (image : ImageLoaded base s.mem)
    (pc : s.rip = base + 46#64) (live : s.ms = none)
    (canonicalRefusal : canonical (rejectedAt base) = true) :
    ∃ finish, LocalPath base s finish (outputGateTrace base s.regs.r14
      (decide ((s.mem.readSize .q s.regs.r14).toNat < 24))) ∧ OutputGate base s finish := by
  let a := moveWord s .rax (s.regs.r12 + 65535#64) 8
  generalize evaluated : step (wordShift .shr .rax 16#8) a = b
  let c := moveWord b .rax (needed s.regs.r12) 5
  let d := loadWord c .rcx .r14 0 3
  let e := subWord d .rcx 24#64 4
  let cap := s.mem.readSize .q s.regs.r14
  have pcA : a.rip = base + 54#64 := by
    change s.rip + 8#64 = _
    rw [pc, BitVec.add_assoc]; rfl
  have aLive : a.ms = none := by
    simp only [a, moveWord, assign_ms, live]
  have shiftFits : (16#8).toNat < 64 := by decide
  have afterShift := shiftRight_tag a .rax 16#8 shiftFits aLive
  dsimp only at afterShift
  rw [evaluated] at afterShift
  obtain ⟨bRegs, bMemory, bLive, bNext⟩ := afterShift
  have bMem : b.mem = s.mem := by
    rw [bMemory]
    simp only [a, moveWord, assign]
  have pcB : b.rip = base + 58#64 := by rw [bNext, pcA, BitVec.add_assoc]; rfl
  have pcC : c.rip = base + 63#64 := by
    simp only [c, moveWord, assign_rip, pcB, BitVec.add_assoc]
    rfl
  have pcD : d.rip = base + 66#64 := by
    simp only [d, load_rip, pcC, BitVec.add_assoc]
    rfl
  have pcE : e.rip = base + 70#64 := by
    simp only [e, subWord, assign, pcD, BitVec.add_assoc]
    rfl
  have output : c.regs.r14 = s.regs.r14 := by
    change b.regs.r14 = _
    simp only [bRegs, a, moveWord, assign, Regs.set]
  have dCapacity : d.regs.rcx = cap := by
    change c.mem.readSize .q (c.regs.r14 + 0#64) = _
    rw [output, BitVec.add_zero]
    change b.mem.readSize .q s.regs.r14 = _
    simpa only [cap] using congrArg (fun m : Mem => m.readSize .q s.regs.r14) bMem
  have carry : Cc.b.eval e.flags = decide (cap.toNat < 24) := by
    change (Flags.sub .q d.regs.rcx 24#64 d.flags).cf = _
    simpa only [dCapacity, show (24#64).toNat = 24 by decide] using compare_borrow d d.regs.rcx 24#64
  have full : e.regs.rcx = cap - 24#64 := by
    change d.regs.rcx - 24#64 = _
    rw [dCapacity]
  have wanted : e.regs.rax = needed s.regs.r12 := by
    simp only [e, d, c, subWord, loadWord, moveWord, assign, Regs.set, Regs.get]
  have memory : e.mem = s.mem := bMem
  have kept (reg : GPR) (r1 : reg ≠ .rax) (r2 : reg ≠ .rcx) :
      e.regs.get reg = s.regs.get reg := by
    change (((b.regs.set .rax _).set .rcx _).set .rcx _).get reg = _
    rw [bRegs]
    cases reg <;> simp [a, moveWord, assign, Regs.get, Regs.set] at r1 r2 ⊢
  have aSite : siteAt 46 = some ⟨46, [0x49, 0x8d, 0x84, 0x24, 0xff, 0xff, 0, 0],
      ⟨.lea .q .rax {base := some .r12, disp := 65535#64}, 8⟩⟩ := by decide +kernel
  have bSite : siteAt 54 = some ⟨54, [0x48, 0xc1, 0xe8, 0x10], wordShift .shr .rax 16⟩ := by decide +kernel
  have cSite : siteAt 58 = some ⟨58, [0x49, 0x8d, 0x44, 0xc4, 0x0a],
      ⟨.lea .q .rax {base := some .r12, index := some .rax, scale := .s8, disp := 10}, 5⟩⟩ := by decide +kernel
  have dSite : siteAt 63 = some ⟨63, [0x49, 0x8b, 0x0e], ⟨.mov .q (.reg .rcx) (.mem {base := some .r14}), 3⟩⟩ := by decide +kernel
  have eSite : siteAt 66 = some ⟨66, [0x48, 0x83, 0xe9, 0x18], ⟨.bin .sub .q (.reg .rcx) (.imm 24), 4⟩⟩ := by decide +kernel
  have fSite : siteAt 70 = some ⟨70, [0x0f, 0x82, 0x7e, 1, 0, 0], ⟨.jcc .b 382#64, 6⟩⟩ := by decide +kernel
  have gSite : siteAt 76 = some ⟨76, [0x48, 0x39, 0xc1], ⟨.bin .cmp .q (.reg .rcx) (.reg .rax), 3⟩⟩ := by decide +kernel
  have hSite : siteAt 79 = some ⟨79, [0x0f, 0x82, 0x75, 1, 0, 0], ⟨.jcc .b 373#64, 6⟩⟩ := by decide +kernel
  have work :
      step ⟨.lea .q .rax {base := some .r12, disp := 65535#64}, 8⟩ s = a := by
    have offset : ({base := some .r12, disp := 65535#64} : Ea).offset s (s.rip + 8#64) =
        s.regs.r12 + 65535#64 := by simp [Ea.offset, Regs.get]
    rw [lea_word _ _ _ _ live rfl, offset]
  have first := LocalPath.atInstruction (before := s) (after := a)
    (offset := 46) (bytes := [0x49, 0x8d, 0x84, 0x24, 0xff, 0xff, 0, 0])
    (instr := ⟨.lea .q .rax {base := some .r12, disp := 65535#64}, 8⟩) aSite image pc live work aLive
  have aImage : ImageLoaded base a.mem := by simpa only [a, moveWord, assign] using image
  have second := LocalPath.atInstruction (before := a) (after := b) bSite aImage pcA aLive evaluated bLive
  have bImage : ImageLoaded base b.mem := bMem.symm ▸ image
  have third := LocalPath.atInstruction (before := b) (after := c) cSite bImage pcB bLive
    (by rw [lea_word _ _ _ _ bLive rfl]; simp [c, needed, roundedChunks, Ea.offset, bRegs, Regs.set, Regs.get, a,
      moveWord, assign, Scale.toVal]) bLive
  have cImage : ImageLoaded base c.mem := by simpa only [c, moveWord, assign] using bImage
  have cLive : c.ms = none := by simp only [c, moveWord, assign_ms, bLive]
  have dImage : ImageLoaded base d.mem := by simpa only [d, load_mem] using cImage
  have dLive : d.ms = none := by simp only [d, load_live, cLive]
  have fourth := LocalPath.atInstruction (before := c) (after := d) dSite cImage pcC cLive
    (load_eval c .rcx .r14 0 3 cLive) dLive
  have eImage : ImageLoaded base e.mem := by simpa only [e, subWord, assign] using dImage
  have eLive : e.ms = none := by simpa only [e, subWord, assign] using dLive
  have fifth := LocalPath.atInstruction (before := d) (after := e) eSite dImage pcD dLive
    (sub_immediate d .rcx 24 4 dLive) eLive
  have failTarget : e.rip + 6#64 + 382#64 = rejectedAt base := by rw [pcE, rejectedAt]; bv_omega
  have cont : e.rip + 6#64 = base + 76#64 := by rw [pcE, BitVec.add_assoc]; rfl
  let rest := e.setRip (if cap.toNat < 24 then rejectedAt base else base + 76#64)
  have sixth := LocalPath.atInstruction (before := e) (after := rest) fSite eImage pcE eLive (by
    rw [jump_if e .b 382#64 6 eLive (by change canonical (e.rip + 6#64 + 382#64) = true; rw [failTarget]; exact canonicalRefusal)]
    change e.setRip (if Cc.b.eval e.flags then e.rip + 6#64 + 382#64 else e.rip + 6#64) = rest
    rw [carry, failTarget, cont]
    simp [rest]) eLive
  have common := first.append (second.append (third.append (fourth.append (fifth.append sixth))))
  by_cases small : cap.toNat < 24
  · have result : cap.toNat < 24 + (needed s.regs.r12).toNat := by omega
    refine ⟨rest, ?_, ⟨?_, memory, bLive, kept⟩⟩
    · simpa [outputGateTrace, cap, small, observes, Snappy.ReadLength.X86_64.instrAccesses, wordShift,
        pc, pcA, pcB, pcC, pcD, pcE, Ea.addr, Ea.offset, Regs.get, output] using common
    · change (if cap.toNat < 24 then _ else _) = (if cap.toNat < 24 + _ then _ else _)
      simp [small, result]
  · have inCompare : rest.rip = base + 76#64 := by simp [rest, small, Cpu.setRip]
    let yes := cmpWord rest rest.regs.rcx rest.regs.rax 3
    have atBranch : yes.rip = base + 79#64 := by
      change rest.rip + 3#64 = _
      rw [inCompare, BitVec.add_assoc]; rfl
    have condition : Cc.b.eval yes.flags = decide (cap.toNat < 24 + (needed s.regs.r12).toNat) := by
      change (Flags.sub .q e.regs.rcx e.regs.rax e.flags).cf = _
      rw [compare_borrow, full, wanted, BitVec.toNat_sub_of_le (Nat.le_of_not_gt small)]
      change decide (cap.toNat - 24 < _) = _
      apply Bool.eq_iff_iff.mpr
      simp only [decide_eq_true_eq]
      omega
    have finalTarget : yes.rip + 6#64 + 373#64 = rejectedAt base := by rw [atBranch, rejectedAt]; bv_omega
    have finishAt : yes.rip + 6#64 = base + 85#64 := by rw [atBranch, BitVec.add_assoc]; rfl
    let finish := yes.setRip (if cap.toNat < 24 + (needed s.regs.r12).toNat then rejectedAt base else base + 85#64)
    have seventh := LocalPath.atInstruction (before := rest) (after := yes) gSite bImage inCompare bLive
      (compare_regs rest .rcx .rax 3 bLive) bLive
    have eighth := LocalPath.atInstruction (before := yes) (after := finish) hSite bImage atBranch bLive (by
      rw [jump_if yes .b 373#64 6 bLive (by change canonical (yes.rip + 6#64 + 373#64) = true; rw [finalTarget]; exact canonicalRefusal)]
      change yes.setRip (if Cc.b.eval yes.flags then yes.rip + 6#64 + 373#64 else yes.rip + 6#64) = finish
      rw [condition, finalTarget, finishAt]
      simp [finish]) bLive
    refine ⟨finish, ?_, ⟨rfl, memory, bLive, kept⟩⟩
    simpa [outputGateTrace, cap, small, observes, Snappy.ReadLength.X86_64.instrAccesses, wordShift,
      pc, pcA, pcB, pcC, pcD, pcE, inCompare, atBranch, Ea.addr, Ea.offset, Regs.get, output]
      using common.append (seventh.append eighth)

end Snappy.FrameCompress.X86_64

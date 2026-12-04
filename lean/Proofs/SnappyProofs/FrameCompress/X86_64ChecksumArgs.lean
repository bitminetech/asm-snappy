import SnappyProofs.FrameCompress.X86_64RegisterOps

namespace Snappy.FrameCompress.X86_64

open X86
open Snappy.CompressBlock.X86_64 (ContainsByte)
open Snappy.ReadLength.X86_64 (Access)

def checksumCallTrace (base stack : Val) : List (List Access) :=
  [ [⟨.fetch, base + 143#64, 4⟩],
    [⟨.fetch, base + 147#64, 4⟩, ⟨.write, stack, 8⟩],
    [⟨.fetch, base + 151#64, 5⟩, ⟨.write, stack + 8#64, 8⟩],
    [⟨.fetch, base + 156#64, 3⟩], [⟨.fetch, base + 159#64, 5⟩],
    [⟨.fetch, base + 164#64, 5⟩, ⟨.write, stack - 8#64, 8⟩] ]

def descriptorWords (s : Cpu) : Mem :=
  (s.mem.writeSize .q s.regs.rsp (s.regs.rbx + s.regs.r15)).writeSize .q (s.regs.rsp + 8#64) s.regs.rax

structure ChecksumArgs (base : Val) (before after : Cpu) : Prop where
  pc : after.rip = crcBase base
  stack : after.regs.rsp = before.regs.rsp - 8#64
  descriptor : after.regs.rdi = before.regs.rsp
  output : after.regs.rsi = before.regs.rsp + 16#64
  memory : after.mem = (descriptorWords before).writeSize .q (before.regs.rsp - 8#64) (base + 169#64)
  kept : ∀ reg : GPR, reg ≠ .rsp → reg ≠ .rcx → reg ≠ .rdi → reg ≠ .rsi →
    after.regs.get reg = before.regs.get reg
  live : after.ms = none

set_option maxRecDepth 32768 in
set_option maxHeartbeats 12000000 in
theorem replay_crc_arguments {base : Val} {s : Cpu} (image : ImageLoaded base s.mem)
    (pc : s.rip = base + 143#64) (live : s.ms = none)
    (crcExecutable : canonical (crcBase base) = true)
    (apart : ∀ i < 478, ∀ offset ∈ [0#64, 8#64],
      ¬ ContainsByte (s.regs.rsp + offset) 8 (base + BitVec.ofNat 64 i)) :
    ∃ finish, LocalPath base s finish (checksumCallTrace base s.regs.rsp) ∧ ChecksumArgs base s finish := by
  let a := moveWord s .rcx (s.regs.rbx + s.regs.r15) 4
  let b := storeWord a .q s.regs.rsp (s.regs.rbx + s.regs.r15) 4
  let c := storeWord b .q (s.regs.rsp + 8#64) s.regs.rax 5
  let d := moveWord c .rdi s.regs.rsp 3
  let e := moveWord d .rsi (s.regs.rsp + 16#64) 5
  let finish := (e.push .q (base + 169#64)).setRip (crcBase base)
  have pcA : a.rip = base + 147#64 := by change s.rip + 4#64 = _; rw [pc, BitVec.add_assoc]; rfl
  have pcB : b.rip = base + 151#64 := by change a.rip + 4#64 = _; rw [pcA, BitVec.add_assoc]; rfl
  have pcC : c.rip = base + 156#64 := by change b.rip + 5#64 = _; rw [pcB, BitVec.add_assoc]; rfl
  have pcD : d.rip = base + 159#64 := by change c.rip + 3#64 = _; rw [pcC, BitVec.add_assoc]; rfl
  have pcE : e.rip = base + 164#64 := by change d.rip + 5#64 = _; rw [pcD, BitVec.add_assoc]; rfl
  have link : e.rip + 5#64 = base + 169#64 := by rw [pcE, BitVec.add_assoc]; rfl
  have bImage : ImageLoaded base b.mem := by
    apply ImageLoaded.after_store (size := .q) (address := s.regs.rsp)
      (value := s.regs.rbx + s.regs.r15) image
    intro i hi
    simpa only [BitVec.add_zero, Size.bytes] using apart i hi 0#64 (by simp)
  have cImage : ImageLoaded base c.mem := ImageLoaded.after_store (size := .q) (address := s.regs.rsp + 8#64) (value := s.regs.rax) bImage
    (fun i hi => by simpa only [Size.bytes] using apart i hi 8#64 (by simp))
  have aSite : siteAt 143 = some ⟨143, [0x4a, 0x8d, 0x0c, 0x3b], ⟨.lea .q .rcx {base := some .rbx, index := some .r15}, 4⟩⟩ := by decide +kernel
  have bSite : siteAt 147 = some ⟨147, [0x48, 0x89, 0x0c, 0x24], ⟨.mov .q (.mem {base := some .rsp, disp := 0#64}) (.reg .rcx), 4⟩⟩ := by decide +kernel
  have cSite : siteAt 151 = some ⟨151, [0x48, 0x89, 0x44, 0x24, 0x08], ⟨.mov .q (.mem {base := some .rsp, disp := 8}) (.reg .rax), 5⟩⟩ := by decide +kernel
  have dSite : siteAt 156 = some ⟨156, [0x48, 0x89, 0xe7], ⟨.mov .q (.reg .rdi) (.reg .rsp), 3⟩⟩ := by decide +kernel
  have eSite : siteAt 159 = some ⟨159, [0x48, 0x8d, 0x74, 0x24, 0x10], ⟨.lea .q .rsi {base := some .rsp, disp := 16#64}, 5⟩⟩ := by decide +kernel
  have fSite : siteAt 164 = some ⟨164, [0xe8, 0x47, 0xf9, 0xff, 0xff], ⟨.call (.rel 0xfffffffffffff947#64), 5⟩⟩ := by decide +kernel
  have first := LocalPath.atInstruction (before := s) (after := a) aSite image pc live (by
    rw [lea_word _ _ _ _ live rfl]
    simp [a, Ea.offset, Regs.get, Scale.toVal]) live
  have second := LocalPath.atInstruction (before := a) (after := b) bSite image pcA live (by
    have keepSP : a.regs.rsp = s.regs.rsp := rfl
    have value : a.regs.rcx = s.regs.rbx + s.regs.r15 := rfl
    change step ⟨.mov .q (.mem {base := some .rsp, disp := 0#64}) (.reg .rcx), 4⟩ a = b
    rw [store_q a .rsp .rcx 0#64 4 live]
    simp only [Regs.get, BitVec.add_zero, keepSP, value, b]) live
  have third := LocalPath.atInstruction (before := b) (after := c) cSite bImage pcB live (store_q b .rsp .rax 8 5 live) live
  have fourth := LocalPath.atInstruction (before := c) (after := d) dSite cImage pcC live (move_register c .rdi .rsp 3 live) live
  have fifth := LocalPath.atInstruction (before := d) (after := e) eSite cImage pcD live (by
    have shift := lea_word d .rsi {base := some .rsp, disp := 16#64} 5 live rfl
    have same : d.regs.rsp = s.regs.rsp := rfl
    simpa [e, Ea.offset, Regs.get, same] using shift) live
  have jumped : e.rip + 5#64 + 0xfffffffffffff947#64 = crcBase base := by rw [pcE, crc_target]
  have sixth := LocalPath.atInstruction (before := e) (after := finish) fSite cImage pcE live (by
    have runs := call_effect e 0xfffffffffffff947#64 live (jumped.symm ▸ crcExecutable)
    rw [jumped, link] at runs
    exact runs) live
  refine ⟨finish, ?_, ⟨rfl, rfl, rfl, rfl, ?_, ?_, live⟩⟩
  · have aSP : a.regs.rsp = s.regs.rsp := rfl
    have bSP : b.regs.rsp = s.regs.rsp := rfl
    have eSP : e.regs.rsp = s.regs.rsp := rfl
    simpa [checksumCallTrace, observes, Snappy.ReadLength.X86_64.instrAccesses, pc, pcA, pcB, pcC,
      pcD, pcE, Ea.addr, Ea.offset, Regs.get, aSP, bSP, eSP] using
      first.append (second.append (third.append (fourth.append (fifth.append sixth))))
  · rfl
  · intro reg r1 r2 r3 r4
    cases reg <;> first | contradiction | rfl

end Snappy.FrameCompress.X86_64

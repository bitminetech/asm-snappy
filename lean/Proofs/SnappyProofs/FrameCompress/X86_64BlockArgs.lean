import SnappyProofs.FrameCompress.X86_64RegisterOps

namespace Snappy.FrameCompress.X86_64
open X86
open Snappy.CompressBlock.X86_64 (ContainsByte)
open Snappy.ReadLength.X86_64 (Access)

def encoderCallTrace (base stack : Val) : List (List Access) :=
  [[⟨.fetch, base + 215#64, 5⟩, ⟨.write, stack + 24#64, 8⟩],
    [⟨.fetch, base + 220#64, 3⟩], [⟨.fetch, base + 223#64, 4⟩], [⟨.fetch, base + 227#64, 5⟩],
    [⟨.fetch, base + 232#64, 5⟩, ⟨.write, stack - 8#64, 8⟩]]

structure EncoderArgs (base : Val) (before ready : Cpu) : Prop where
  pc : ready.rip = blockBase base
  live : ready.ms = none
  sp : ready.regs.rsp = before.regs.rsp - 8#64
  span : ready.regs.rdi = before.regs.rsp
  scratch : ready.regs.rsi = before.regs.r13 + 8#64
  cursor : ready.regs.rdx = before.regs.rsp + 24#64
  mem : ready.mem = (before.mem.writeSize .q (before.regs.rsp + 24#64) before.regs.rdi).writeSize
    .q (before.regs.rsp - 8#64) (base + 237#64)
  keep : ∀ r : GPR, r ≠ .rsp → r ≠ .rdi → r ≠ .rsi → r ≠ .rdx → ready.regs.get r = before.regs.get r

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
theorem replay_encoder_args {base : Val} {s : Cpu}
    (image : ImageLoaded base s.mem) (pc : s.rip = base + 215#64) (live : s.ms = none)
    (target : canonical (blockBase base) = true)
    (away : ∀ i < 478, ¬ ContainsByte (s.regs.rsp + 24#64) 8 (base + BitVec.ofNat 64 i)) :
    ∃ ready, LocalPath base s ready (encoderCallTrace base s.regs.rsp) ∧ EncoderArgs base s ready := by
  let a := storeWord s .q (s.regs.rsp + 24#64) s.regs.rdi 5
  let b := moveWord a .rdi s.regs.rsp 3
  let c := moveWord b .rsi (s.regs.r13 + 8#64) 4
  let d := moveWord c .rdx (s.regs.rsp + 24#64) 5
  let ready := (d.push .q (base + 237#64)).setRip (blockBase base)
  have pcA : a.rip = base + 220#64 := by change s.rip + 5#64 = _; rw [pc, BitVec.add_assoc]; rfl
  have pcB : b.rip = base + 223#64 := by change a.rip + 3#64 = _; rw [pcA, BitVec.add_assoc]; rfl
  have pcC : c.rip = base + 227#64 := by change b.rip + 4#64 = _; rw [pcB, BitVec.add_assoc]; rfl
  have pcD : d.rip = base + 232#64 := by change c.rip + 5#64 = _; rw [pcC, BitVec.add_assoc]; rfl
  have link : d.rip + 5#64 = base + 237#64 := by rw [pcD, BitVec.add_assoc]; rfl
  have direct : d.rip + 5#64 + 0xfffffffffffff953#64 = blockBase base := by rw [pcD, block_target]
  have aImage : ImageLoaded base a.mem := ImageLoaded.after_store (size := .q) image away
  have aSite : siteAt 215 = some ⟨215, [0x48, 0x89, 0x7c, 0x24, 0x18],
      ⟨.mov .q (.mem {base := some .rsp, disp := 24#64}) (.reg .rdi), 5⟩⟩ := by decide +kernel
  have bSite : siteAt 220 = some ⟨220, [0x48, 0x89, 0xe7], ⟨.mov .q (.reg .rdi) (.reg .rsp), 3⟩⟩ := by decide +kernel
  have cSite : siteAt 223 = some ⟨223, [0x49, 0x8d, 0x75, 0x08], ⟨.lea .q .rsi {base := some .r13, disp := 8#64}, 4⟩⟩ := by decide +kernel
  have dSite : siteAt 227 = some ⟨227, [0x48, 0x8d, 0x54, 0x24, 0x18], ⟨.lea .q .rdx {base := some .rsp, disp := 24#64}, 5⟩⟩ := by decide +kernel
  have eSite : siteAt 232 = some ⟨232, [0xe8, 0x53, 0xf9, 0xff, 0xff], ⟨.call (.rel 0xfffffffffffff953#64), 5⟩⟩ := by decide +kernel
  have cValue : b.regs.r13 = s.regs.r13 := rfl
  have dValue : c.regs.rsp = s.regs.rsp := rfl
  have first := LocalPath.atInstruction (before := s) (after := a) aSite image pc live (store_q s .rsp .rdi 24#64 5 live) live
  have second := LocalPath.atInstruction (before := a) (after := b) bSite aImage pcA live (move_register a .rdi .rsp 3 live) live
  have third := LocalPath.atInstruction (before := b) (after := c) cSite aImage pcB live (by
    have effect := lea_word b .rsi {base := some .r13, disp := 8#64} 4 live rfl
    simpa [c, Ea.offset, Regs.get, cValue] using effect) live
  have fourth := LocalPath.atInstruction (before := c) (after := d) dSite aImage pcC live (by
    have effect := lea_word c .rdx {base := some .rsp, disp := 24#64} 5 live rfl
    simpa [d, Ea.offset, Regs.get, dValue] using effect) live
  have call := LocalPath.atInstruction (before := d) (after := ready) eSite aImage pcD live (by
    have effect := call_effect d 0xfffffffffffff953#64 live (direct.symm ▸ target)
    rw [direct, link] at effect
    exact effect) live
  refine ⟨ready, ?_, ⟨rfl, live, rfl, rfl, rfl, rfl, rfl, ?_⟩⟩
  · have dSP : d.regs.rsp = s.regs.rsp := rfl
    simpa [encoderCallTrace, observes, Snappy.ReadLength.X86_64.instrAccesses, pc, pcA, pcB, pcC, pcD,
      Ea.addr, Ea.offset, Regs.get, dSP] using
      first.append (second.append (third.append (fourth.append call)))
  · intro r w x y z
    cases r <;> first | contradiction | rfl

end Snappy.FrameCompress.X86_64

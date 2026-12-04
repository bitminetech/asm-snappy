import SnappyProofs.FrameCompress.X86_64CopyGates

namespace Snappy.FrameCompress.X86_64
open X86
open Snappy.ReadLength.X86_64 (Access)

def advanceTrace (base frame : Val) : List (List Access) :=
  [[⟨.fetch, base + 422#64, 5⟩, ⟨.read, frame + 8#64, 8⟩],
    [⟨.fetch, base + 427#64, 5⟩]]

set_option linter.unusedSimpArgs false in
private theorem add_memory (s : Cpu) (live : s.ms = none) :
    let amount := s.mem.readSize .q (s.regs.rsp + 8#64)
    step ⟨.bin .add .q (.reg .r15) (.mem {base := some .rsp, disp := 8#64}), 5⟩ s =
      binaryResult s .r15 (s.regs.r15 + amount) (Flags.add .q s.regs.r15 amount s.flags) 5 := by
  simp [step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.getReg,
    Cpu.writeOperand, Cpu.setReg, Cpu.setRip, Cpu.setFlags, Cpu.readMem, Ea.addr, Ea.offset,
    Flags.addResult, Value.trunc_q, Value.writeView, binaryResult, assign, Regs.get]

set_option maxRecDepth 140000 in
theorem replay_advance {base : Val} {s : Cpu} (image : ImageLoaded base s.mem)
    (pc : s.rip = base + 422#64) (live : s.ms = none) (target : canonical (base + 116#64) = true) :
    ∃ finish, LocalPath base s finish (advanceTrace base s.regs.rsp) ∧
      finish.rip = base + 116#64 ∧ finish.ms = none ∧ finish.mem = s.mem ∧
      finish.regs = s.regs.set .r15 (s.regs.r15 + s.mem.readSize .q (s.regs.rsp + 8#64)) := by
  let amount := s.mem.readSize .q (s.regs.rsp + 8#64)
  let a := binaryResult s .r15 (s.regs.r15 + amount) (Flags.add .q s.regs.r15 amount s.flags) 5
  let finish := a.setRip (base + 116#64)
  have pcA : a.rip = base + 427#64 := by
    change s.rip + 5#64 = _
    rw [pc, BitVec.add_assoc]
    rfl
  have next : a.rip + 5#64 + 0xfffffffffffffec4#64 = base + 116#64 := by rw [pcA]; bv_omega
  have firstSite : siteAt 422 = some ⟨422, [0x4c,0x03,0x7c,0x24,8],
    ⟨.bin .add .q (.reg .r15) (.mem {base := some .rsp, disp := 8#64}), 5⟩⟩ := by decide +kernel
  have lastSite : siteAt 427 = some ⟨427, [0xe9,0xc4,0xfe,0xff,0xff],
    ⟨.jmp (.rel 0xfffffffffffffec4#64), 5⟩⟩ := by decide +kernel
  have first := LocalPath.atInstruction (before := s) (after := a) firstSite image pc live (add_memory s live) live
  have last := LocalPath.atInstruction (before := a) (after := finish) lastSite image pcA live (by
    have target' : canonical (a.rip + 5#64 + 0xfffffffffffffec4#64) = true :=
      (congrArg canonical next).trans target
    exact (direct_jump a 0xfffffffffffffec4#64 5 live target').trans (congrArg a.setRip next)) live
  refine ⟨finish, ?_, rfl, live, rfl, rfl⟩
  simpa [advanceTrace, observes, Snappy.ReadLength.X86_64.instrAccesses, Ea.addr, Ea.offset,
    Regs.get, pc, pcA] using first.append last

set_option maxRecDepth 32768 in
theorem replay_copy_join {base : Val} {s : Cpu} (image : ImageLoaded base s.mem)
    (pc : s.rip = base + 342#64) (live : s.ms = none) (target : canonical (base + 422#64) = true) :
    LocalPath base s (s.setRip (base + 422#64)) [[⟨.fetch, base + 342#64, 2⟩]] := by
  have next : s.rip + 2#64 + 78#64 = base + 422#64 := by rw [pc]; bv_omega
  have encoded : siteAt 342 = some ⟨342, [0xeb,0x4e], ⟨.jmp (.rel 78#64), 2⟩⟩ := by decide +kernel
  have path := LocalPath.atInstruction (before := s) (after := s.setRip (base + 422#64)) encoded image pc live (by
    have h := direct_jump s 78 2 live (by change canonical (s.rip + 2#64 + 78#64) = true; exact next ▸ target)
    change step _ s = s.setRip (s.rip + 2#64 + 78#64) at h
    rw [next] at h
    exact h) live
  simpa [observes, Snappy.ReadLength.X86_64.instrAccesses, pc] using path

end Snappy.FrameCompress.X86_64

import SnappyProofs.Compress.X86_64Scalar
import SnappyProofs.CompressBlock.X86_64LoadInput

namespace Snappy.Compress.X86_64

open X86
open Snappy.CompressBlock.X86_64 (Site loadWord load_eval)
open Snappy.CompressBlock.X86_64 (Access readOperandAccess)

def headerTrace (base header : Val) : List Access :=
  [.fetch (base + 10) 4, .retire (base + 14),
    .fetch (base + 14) 4, .read (header + 8) 8, .retire (base + 18),
    .fetch (base + 18) 4, .retire (base + 22),
    .fetch (base + 22) 4, .read (header + 16) 8, .retire (base + 26),
    .fetch (base + 26) 3, .retire (base + 29),
    .fetch (base + 29) 3, .retire (base + 32)]

structure Headers (base : Val) (before after : Cpu) : Prop where
  pc : after.rip = base + 32#64
  sp : after.regs.rsp = before.regs.rsp - 40#64
  source : after.regs.rbx = before.regs.rdi + before.mem.readSize .q (before.regs.rdi + 8#64)
  count : after.regs.r12 = before.mem.readSize .q (before.regs.rdi + 16#64)
  scratch : after.regs.r13 = before.regs.rsi
  output : after.regs.r14 = before.regs.rdx
  memory : after.mem = before.mem
  live : after.ms = none

set_option maxRecDepth 32768 in
set_option maxHeartbeats 12000000 in
theorem replay_headers {base : Val} {s : Cpu} (image : ImageLoaded base s.mem)
    (live : s.ms = none) (pc : s.rip = base + 10#64) :
    ∃ finish, Path base s finish 6 (headerTrace base s.regs.rdi) ∧ Headers base s finish := by
  let a := subWord s .rsp 40#64 4
  let b := loadWord a .rax .rdi 8#64 4
  let c := moveWord b .rbx (b.regs.rdi + b.regs.rax) 4
  let d := loadWord c .r12 .rdi 16#64 4
  let e := moveWord d .r13 d.regs.rsi 3
  let finish := moveWord e .r14 e.regs.rdx 3
  have pcA : a.rip = base + 14#64 := by
    change s.rip + 4#64 = _
    rw [pc, BitVec.add_assoc]; rfl
  have pcB : b.rip = base + 18#64 := by
    change a.rip + 4#64 = _
    rw [pcA, BitVec.add_assoc]; rfl
  have pcC : c.rip = base + 22#64 := by
    change b.rip + 4#64 = _
    rw [pcB, BitVec.add_assoc]; rfl
  have pcD : d.rip = base + 26#64 := by
    change c.rip + 4#64 = _
    rw [pcC, BitVec.add_assoc]; rfl
  have pcE : e.rip = base + 29#64 := by
    change d.rip + 3#64 = _
    rw [pcD, BitVec.add_assoc]; rfl
  have endPC : finish.rip = base + 32#64 := by
    change e.rip + 3#64 = _
    rw [pcE, BitVec.add_assoc]; rfl
  have iA : siteAt 10 = some ⟨10, [0x48, 0x83, 0xec, 0x28], ⟨.bin .sub .q (.reg .rsp) (.imm 40), 4⟩⟩ := by
    decide +kernel
  have iB : siteAt 14 = some ⟨14, [0x48, 0x8b, 0x47, 0x08], ⟨.mov .q (.reg .rax) (.mem {base := some .rdi, disp := 8}), 4⟩⟩ := by
    decide +kernel
  have iC : siteAt 18 = some ⟨18, [0x48, 0x8d, 0x1c, 0x07], ⟨.lea .q .rbx {base := some .rdi, index := some .rax}, 4⟩⟩ := by
    decide +kernel
  have iD : siteAt 22 = some ⟨22, [0x4c, 0x8b, 0x67, 0x10], ⟨.mov .q (.reg .r12) (.mem {base := some .rdi, disp := 16}), 4⟩⟩ := by
    decide +kernel
  have iE : siteAt 26 = some ⟨26, [0x49, 0x89, 0xf5], ⟨.mov .q (.reg .r13) (.reg .rsi), 3⟩⟩ := by
    decide +kernel
  have iF : siteAt 29 = some ⟨29, [0x49, 0x89, 0xd6], ⟨.mov .q (.reg .r14) (.reg .rdx), 3⟩⟩ := by
    decide +kernel
  have first := Path.atInstruction (before := s) (after := a) iA image pc live (sub_immediate s .rsp 40 4 live) live
  have second := Path.atInstruction (before := a) (after := b) iB image pcA live (load_eval a .rax .rdi 8 4 live) live
  have third : Path base b c 1 _ := Path.atInstruction (before := b) (after := c) iC image pcB live
    (show step _ b = c by rw [lea_word b .rbx _ 4 live rfl]; simp [c, Ea.offset, Regs.get, Scale.toVal]) live
  have fourth := Path.atInstruction (before := c) (after := d) iD image pcC live (load_eval c .r12 .rdi 16 4 live) live
  have fifth := Path.atInstruction (before := d) (after := e) iE image pcD live (move_register d .r13 .rsi 3 live) live
  have sixth := Path.atInstruction (before := e) (after := finish) iF image pcE live (move_register e .r14 .rdx 3 live) live
  refine ⟨finish, ?_, ⟨endPC, rfl, rfl, rfl, rfl, rfl, rfl, live⟩⟩
  have traced := first.append (second.append (third.append (fourth.append (fifth.append sixth))))
  have argA : a.regs.rdi = s.regs.rdi := rfl
  have argC : c.regs.rdi = s.regs.rdi := rfl
  simpa [headerTrace, wrapperObservation, Site.observation, Site.dataAccesses, readOperandAccess, pc, pcA, pcB, pcC, endPC,
    pcD, pcE, Ea.addr, Ea.offset, Regs.get, argA, argC] using traced

end Snappy.Compress.X86_64

import SnappyProofs.Compress.X86_64RegisterOps

namespace Snappy.Compress.X86_64

open X86
open Snappy.CompressBlock.X86_64 (Access Site readOperandAccess ContainsByte)

set_option maxRecDepth 32768
set_option maxHeartbeats 15000000
set_option linter.unusedSimpArgs false

def argsMemory (base : Val) (s : Cpu) : Mem :=
  let sp := s.regs.rsp
  let source := s.regs.rbx + s.regs.r15
  (((s.mem.writeSize .q (sp + 8#64) source).writeSize .q (sp + 16#64) s.regs.rax).writeSize
    .q (sp - 8#64) (base + 207#64))

def argsTrace (base sp : Val) : List Access :=
  [.fetch (base + 173) 4, .retire (base + 177),
   .fetch (base + 177) 5, .write (sp + 8) 8, .retire (base + 182),
   .fetch (base + 182) 5, .write (sp + 16) 8, .retire (base + 187),
   .fetch (base + 187) 3, .retire (base + 190),
   .fetch (base + 190) 5, .retire (base + 195),
   .fetch (base + 195) 4, .retire (base + 199),
   .fetch (base + 199) 3, .retire (base + 202),
   .fetch (base + 202) 5, .write (sp - 8) 8, .retire (blockBase base)]

structure EncoderArgs (base : Val) (before ready : Cpu) : Prop where
  pc : ready.rip = blockBase base
  live : ready.ms = none
  sp : ready.regs.rsp = before.regs.rsp - 8#64
  span : ready.regs.rdi = before.regs.rsp + 8#64
  scratch : ready.regs.rsi = before.regs.r13 + 8#64
  cursor : ready.regs.rdx = before.regs.rsp
  memory : ready.mem = argsMemory base before
  advanced : ready.regs.r15 = before.regs.r15 + before.regs.rax
  keep : ∀ r : GPR, r ≠ .rsp → r ≠ .rdi → r ≠ .rsi → r ≠ .rdx → r ≠ .r15 → r ≠ .rcx →
    ready.regs.get r = before.regs.get r

private theorem add_reg (s : Cpu) (live : s.ms = none) :
    step ⟨.bin .add .q (.reg .r15) (.reg .rax), 3⟩ s =
      binaryResult s .r15 (s.regs.r15 + s.regs.rax) (Flags.add .q s.regs.r15 s.regs.rax s.flags) 3 := by
  simp [step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.getReg,
    Cpu.writeOperand, Cpu.setReg, Cpu.setRip, Cpu.setFlags, Flags.addResult, Value.trunc_q, Value.writeView,
    binaryResult, assign, Regs.get]

private theorem call_effect (s : Cpu) (delta : Val) (live : s.ms = none)
    (target : canonical (s.rip + 5#64 + delta) = true) :
    step ⟨.call (.rel delta), 5⟩ s =
      (s.push .q (s.rip + 5#64)).setRip (s.rip + 5#64 + delta) := by
  simp [step, Cpu.stopped, live, target, Cpu.setRip]

theorem replay_encoder_args {base : Val} {s : Cpu}
    (image : ImageLoaded base s.mem) (pc : s.rip = base + 173#64) (live : s.ms = none)
    (target : canonical (blockBase base) = true)
    (away8 : ∀ i < 263, ¬ContainsByte (s.regs.rsp + 8#64) 8 (base + BitVec.ofNat 64 i))
    (away16 : ∀ i < 263, ¬ContainsByte (s.regs.rsp + 16#64) 8 (base + BitVec.ofNat 64 i)) :
    ∃ ready, Path base s ready 8 (argsTrace base s.regs.rsp) ∧ EncoderArgs base s ready := by
  let a := moveWord s .rcx (s.regs.rbx + s.regs.r15) 4
  let b := storeWord a .q (s.regs.rsp + 8#64) a.regs.rcx 5
  let c := storeWord b .q (s.regs.rsp + 16#64) s.regs.rax 5
  let d := binaryResult c .r15 (s.regs.r15 + s.regs.rax) (Flags.add .q s.regs.r15 s.regs.rax c.flags) 3
  let e := moveWord d .rdi (s.regs.rsp + 8#64) 5
  let f := moveWord e .rsi (s.regs.r13 + 8#64) 4
  let g := moveWord f .rdx s.regs.rsp 3
  let ready := (g.push .q (base + 207#64)).setRip (blockBase base)
  have pcA : a.rip = base + 177#64 := by change s.rip + 4#64 = _; rw [pc, BitVec.add_assoc]; rfl
  have pcB : b.rip = base + 182#64 := by change a.rip + 5#64 = _; rw [pcA, BitVec.add_assoc]; rfl
  have pcC : c.rip = base + 187#64 := by change b.rip + 5#64 = _; rw [pcB, BitVec.add_assoc]; rfl
  have pcD : d.rip = base + 190#64 := by change c.rip + 3#64 = _; rw [pcC, BitVec.add_assoc]; rfl
  have pcE : e.rip = base + 195#64 := by change d.rip + 5#64 = _; rw [pcD, BitVec.add_assoc]; rfl
  have pcF : f.rip = base + 199#64 := by change e.rip + 4#64 = _; rw [pcE, BitVec.add_assoc]; rfl
  have pcG : g.rip = base + 202#64 := by change f.rip + 3#64 = _; rw [pcF, BitVec.add_assoc]; rfl
  have link : g.rip + 5#64 = base + 207#64 := by rw [pcG, BitVec.add_assoc]; rfl
  have direct : g.rip + 5#64 + 0xfffffffffffffb81#64 = blockBase base := by rw [link, blockBase]; bv_omega
  have bImage : ImageLoaded base b.mem := ImageLoaded.after_store (size := .q) image away8
  have cImage : ImageLoaded base c.mem := ImageLoaded.after_store (size := .q) bImage away16
  have aSite : siteAt 173 = some ⟨173, [0x4a, 0x8d, 0x0c, 0x3b],
      ⟨.lea .q .rcx {base := some .rbx, index := some .r15}, 4⟩⟩ := by decide +kernel
  have bSite : siteAt 177 = some ⟨177, [0x48, 0x89, 0x4c, 0x24, 8],
      ⟨.mov .q (.mem {base := some .rsp, disp := 8#64}) (.reg .rcx), 5⟩⟩ := by decide +kernel
  have cSite : siteAt 182 = some ⟨182, [0x48, 0x89, 0x44, 0x24, 16],
      ⟨.mov .q (.mem {base := some .rsp, disp := 16#64}) (.reg .rax), 5⟩⟩ := by decide +kernel
  have dSite : siteAt 187 = some ⟨187, [0x49, 0x01, 0xc7], ⟨.bin .add .q (.reg .r15) (.reg .rax), 3⟩⟩ := by decide +kernel
  have eSite : siteAt 190 = some ⟨190, [0x48, 0x8d, 0x7c, 0x24, 8],
      ⟨.lea .q .rdi {base := some .rsp, disp := 8#64}, 5⟩⟩ := by decide +kernel
  have fSite : siteAt 195 = some ⟨195, [0x49, 0x8d, 0x75, 8],
      ⟨.lea .q .rsi {base := some .r13, disp := 8#64}, 4⟩⟩ := by decide +kernel
  have gSite : siteAt 199 = some ⟨199, [0x48, 0x89, 0xe2], ⟨.mov .q (.reg .rdx) (.reg .rsp), 3⟩⟩ := by decide +kernel
  have hSite : siteAt 202 = some ⟨202, [0xe8, 0x81, 0xfb, 0xff, 0xff], ⟨.call (.rel 0xfffffffffffffb81#64), 5⟩⟩ := by decide +kernel
  have p := Path.atInstruction (after := a) aSite image pc live (by
    have eval := lea_word s .rcx {base := some .rbx, index := some .r15} 4 live rfl
    simpa [a, Ea.offset, Regs.get, Scale.toVal] using eval) live
  have q := Path.atInstruction (before := a) (after := b) bSite image pcA live (store_q a .rsp .rcx 8 5 live) live
  have r := Path.atInstruction (before := b) (after := c) cSite bImage pcB live (store_q b .rsp .rax 16 5 live) live
  have u := Path.atInstruction (before := c) (after := d) dSite cImage pcC live (add_reg c live) live
  have v := Path.atInstruction (before := d) (after := e) eSite cImage pcD live (by
    have eval := lea_word d .rdi {base := some .rsp, disp := 8#64} 5 live rfl
    have stable : d.regs.rsp = s.regs.rsp := rfl
    simpa [e, Ea.offset, Regs.get, stable] using eval) live
  have w := Path.atInstruction (before := e) (after := f) fSite cImage pcE live (by
    have eval := lea_word e .rsi {base := some .r13, disp := 8#64} 4 live rfl
    have stable : e.regs.r13 = s.regs.r13 := rfl
    simpa [f, Ea.offset, Regs.get, stable] using eval) live
  have x := Path.atInstruction (before := f) (after := g) gSite cImage pcF live (move_register f .rdx .rsp 3 live) live
  have y := Path.atInstruction (before := g) (after := ready) hSite cImage pcG live (by
    have eval := call_effect g 0xfffffffffffffb81#64 live (direct.symm ▸ target)
    rw [direct, link] at eval
    exact eval) live
  refine ⟨ready, ?_, ⟨rfl, live, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩⟩
  · have spA : a.regs.rsp = s.regs.rsp := rfl
    have spB : b.regs.rsp = s.regs.rsp := rfl
    have spG : g.regs.rsp = s.regs.rsp := rfl
    have pcReady : ready.rip = blockBase base := rfl
    simpa [argsTrace, wrapperObservation, Site.observation, Site.dataAccesses, readOperandAccess, pc, pcA, pcB, pcC,
      pcD, pcE, pcF, pcG, pcReady, Ea.addr, Ea.offset, Regs.get, spA, spB, spG] using
      p.append (q.append (r.append (u.append (v.append (w.append (x.append y))))))
  · intro reg w x y z c p
    cases reg <;> first | contradiction | rfl

end Snappy.Compress.X86_64

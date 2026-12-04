import SnappyProofs.Compress.X86_64VarintLoop
import SnappyProofs.Compress.X86_64RegisterOps

namespace Snappy.Compress.X86_64

open X86
open Snappy.CompressBlock.X86_64 (Access Site ContainsByte readOperandAccess)

set_option maxRecDepth 32768
set_option maxHeartbeats 12000000
set_option linter.unusedSimpArgs false

def preparePreamble (s : Cpu) : Cpu :=
  moveWord (moveWord s .rdi (s.regs.r14 + 24#64) 4) .rax s.regs.r12 3

theorem replay_prepare_preamble {base : Val} {s : Cpu} (image : ImageLoaded base s.mem)
    (pc : s.rip = base + 102#64) (live : s.ms = none) :
    let finish := preparePreamble s
    Path base s finish 2 [.fetch (base + 102#64) 4, .retire (base + 106#64),
      .fetch (base + 106#64) 3, .retire (base + 109#64)] ∧
      finish.rip = base + 109#64 ∧ finish.mem = s.mem ∧ finish.ms = none ∧
      finish.regs = (s.regs.set .rdi (s.regs.r14 + 24#64)).set .rax s.regs.r12 := by
  let a := moveWord s .rdi (s.regs.r14 + 24#64) 4
  let t := preparePreamble s
  have apc : a.rip = base + 106#64 := by change s.rip + 4#64 = _; rw [pc, BitVec.add_assoc]; rfl
  have tpc : t.rip = base + 109#64 := by change a.rip + 3#64 = _; rw [apc, BitVec.add_assoc]; rfl
  have iA : siteAt 102 = some ⟨102, [0x49, 0x8d, 0x7e, 0x18],
      ⟨.lea .q .rdi {base := some .r14, disp := 24#64}, 4⟩⟩ := by decide +kernel
  have iB : siteAt 106 = some ⟨106, [0x4c, 0x89, 0xe0], ⟨.mov .q (.reg .rax) (.reg .r12), 3⟩⟩ := by decide +kernel
  have p := Path.atInstruction (after := a) iA image pc live (by
    have ea := lea_word s .rdi {base := some .r14, disp := 24#64} 4 live rfl
    simpa [a, Ea.offset, Regs.get] using ea) live
  have q := Path.atInstruction (before := a) (after := t) iB image apc live (move_register a .rax .r12 3 live) live
  refine ⟨?_, tpc, rfl, live, rfl⟩
  simpa [wrapperObservation, Site.observation, Site.dataAccesses, readOperandAccess, pc, apc, tpc] using p.append q

def zeroDword (s : Cpu) (reg : GPR) (len : Nat) : Cpu :=
  let (af, next) := s.undefBit
  binaryResult next reg 0#64 (Flags.logic .d 0#64 af s.flags) len

theorem zero_dword (s : Cpu) (reg : GPR) (len : Nat) (live : s.ms = none) :
    step ⟨.bin .xor .d (.reg reg) (.reg reg), len⟩ s = zeroDword s reg len := by
  simp [step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem, Cpu.readOperand,
    Cpu.getReg, Cpu.writeOperand, Cpu.setReg, Cpu.setRip, Cpu.setFlags, Value.writeView, Value.trunc,
    Regs.get, binaryResult, assign, Cpu.undefBit, zeroDword]

theorem replay_start_loop {base : Val} {s : Cpu} (image : ImageLoaded base s.mem)
    (pc : s.rip = base + 143#64) (live : s.ms = none)
    (apart : ∀ i < 263, ¬ContainsByte s.regs.rsp 8 (base + BitVec.ofNat 64 i)) :
    ∃ t, Path base s t 2 [.fetch (base + 143#64) 4, .write s.regs.rsp 8, .retire (base + 147#64),
        .fetch (base + 147#64) 3, .retire (base + 150#64)] ∧
      t.rip = base + 150#64 ∧ t.ms = none ∧ t.mem = s.mem.writeSize .q s.regs.rsp s.regs.rdi ∧
      t.regs = s.regs.set .r15 0#64 := by
  let a := storeWord s .q s.regs.rsp s.regs.rdi 4
  let t := zeroDword a .r15 3
  have apc : a.rip = base + 147#64 := by change s.rip + 4#64 = _; rw [pc, BitVec.add_assoc]; rfl
  have tpc : t.rip = base + 150#64 := by change a.rip + 3#64 = _; rw [apc, BitVec.add_assoc]; rfl
  have iA : siteAt 143 = some ⟨143, [0x48, 0x89, 0x3c, 0x24],
      ⟨.mov .q (.mem {base := some .rsp}) (.reg .rdi), 4⟩⟩ := by decide +kernel
  have iB : siteAt 147 = some ⟨147, [0x45, 0x31, 0xff], ⟨.bin .xor .d (.reg .r15) (.reg .r15), 3⟩⟩ := by decide +kernel
  have p := Path.atInstruction (after := a) iA image pc live (by
    simpa [a, Regs.get] using store_q s .rsp .rdi 0#64 4 live) live
  have loaded : ImageLoaded base a.mem := ImageLoaded.after_store (size := .q) image apart
  have q := Path.atInstruction (before := a) (after := t) iB loaded apc live (zero_dword a .r15 3 live) live
  refine ⟨t, ?_, tpc, live, rfl, rfl⟩
  simpa [wrapperObservation, Site.observation, Site.dataAccesses, readOperandAccess, pc, apc, tpc,
    Ea.addr, Ea.offset, Regs.get] using p.append q

end Snappy.Compress.X86_64

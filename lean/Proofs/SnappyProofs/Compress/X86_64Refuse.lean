import SnappyProofs.Compress.X86_64Guards

namespace Snappy.Compress.X86_64

open X86
open Snappy.CompressBlock.X86_64 (Access Site readOperandAccess)

set_option maxRecDepth 32768
set_option maxHeartbeats 10000000

theorem direct_jump (s : Cpu) (delta : Val) (length : Nat) (live : s.ms = none)
    (target : canonical (s.rip + BitVec.ofNat 64 length + delta) = true) :
    step ⟨.jmp (.rel delta), length⟩ s = s.setRip (s.rip + BitVec.ofNat 64 length + delta) := by
  simp [step, Cpu.stopped, live, target, Cpu.setRipChecked, Cpu.setRip]

theorem replay_short {base : Val} {s : Cpu} (image : ImageLoaded base s.mem)
    (live : s.ms = none) (pc : s.rip = base + 236#64) (safe : canonical (base + 248#64) = true) :
    ∃ t, Path base s t 2 [.fetch (base + 236) 5, .retire (base + 241), .fetch (base + 241) 2, .retire (base + 248)] ∧
      t.rip = base + 248#64 ∧ t.ms = none ∧ t.mem = s.mem ∧ t.regs = s.regs.set .rax 1#64 := by
  let a := assign s .rax 1#64 5
  let t := a.setRip (base + 248#64)
  have apc : a.rip = base + 241#64 := by change s.rip + 5#64 = _; rw [pc, BitVec.add_assoc]; rfl
  have dest : a.rip + 2#64 + 5#64 = base + 248#64 := by rw [apc, BitVec.add_assoc, BitVec.add_assoc]; rfl
  have iA : siteAt 236 = some ⟨236, [0xb8, 1, 0, 0, 0], ⟨.mov .d (.reg .rax) (.imm 1#64), 5⟩⟩ := by decide +kernel
  have iB : siteAt 241 = some ⟨241, [0xeb, 5], ⟨.jmp (.rel 5#64), 2⟩⟩ := by decide +kernel
  have p := Path.atInstruction (after := a) iA image pc live (literal32 s .rax 1 5 live) live
  have q := Path.atInstruction (before := a) (after := t) iB image apc live (by
    have result := direct_jump a 5#64 2 live (by change canonical (a.rip + 2#64 + 5#64) = true; rwa [dest])
    rw [show a.rip + BitVec.ofNat 64 2 + 5#64 = base + 248#64 from dest] at result
    exact result) live
  refine ⟨t, ?_, rfl, live, rfl, rfl⟩
  simpa [wrapperObservation, Site.observation, Site.dataAccesses, readOperandAccess, pc, apc, t, Cpu.setRip] using p.append q

theorem replay_large {base : Val} {s : Cpu} (image : ImageLoaded base s.mem)
    (live : s.ms = none) (pc : s.rip = base + 243#64) :
    ∃ t, Path base s t 1 [.fetch (base + 243) 5, .retire (base + 248)] ∧
      t.rip = base + 248#64 ∧ t.ms = none ∧ t.mem = s.mem ∧ t.regs = s.regs.set .rax 3#64 := by
  let t := assign s .rax 3#64 5
  have tpc : t.rip = base + 248#64 := by change s.rip + 5#64 = _; rw [pc, BitVec.add_assoc]; rfl
  have enc : siteAt 243 = some ⟨243, [0xb8, 3, 0, 0, 0], ⟨.mov .d (.reg .rax) (.imm 3#64), 5⟩⟩ := by decide +kernel
  have p := Path.atInstruction (after := t) enc image pc live (literal32 s .rax 3 5 live) live
  refine ⟨t, ?_, tpc, live, rfl, rfl⟩
  simpa [wrapperObservation, Site.observation, Site.dataAccesses, readOperandAccess, pc, tpc] using p

theorem replay_backedge {base : Val} {s : Cpu} (image : ImageLoaded base s.mem)
    (live : s.ms = none) (pc : s.rip = base + 207#64) (safe : canonical (base + 150#64) = true) :
    Path base s (s.setRip (base + 150#64)) 1 [.fetch (base + 207#64) 2, .retire (base + 150#64)] := by
  have destination : s.rip + 2#64 + (-59#64) = base + 150#64 := by rw [pc]; bv_omega
  have enc : siteAt 207 = some ⟨207, [0xeb, 0xc5], ⟨.jmp (.rel (-59#64)), 2⟩⟩ := by decide +kernel
  have p := Path.atInstruction (before := s) (after := s.setRip (base + 150#64)) enc image pc live (by
    have result := direct_jump s (-59#64) 2 live (by change canonical (s.rip + 2#64 + (-59#64)) = true; rwa [destination])
    rw [show s.rip + BitVec.ofNat 64 2 + (-59#64) = base + 150#64 from destination] at result
    exact result) live
  simpa [wrapperObservation, Site.observation, Site.dataAccesses, pc, Cpu.setRip] using p

end Snappy.Compress.X86_64

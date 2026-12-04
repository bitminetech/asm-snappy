import SnappyProofs.CompressBlock.X86_64DataTrace
import SnappyProofs.CompressBlock.X86_64Hash

namespace Snappy.CompressBlock.X86_64

open X86

private theorem retireHashInstruction {base : Val} {s t : Cpu} (site : Site) (instruction : Instr)
    (atSite : siteAt site.offset = some site) (pc : s.rip = base + BitVec.ofNat 64 site.offset)
    (bounded : site.offset < 2 ^ 64) (encoded : site.instruction = instruction)
    (nonret : instruction.op ≠ .ret) (image : ImageLoaded base s.mem) (running : s.ms = none)
    (evaluated : step instruction s = t) (succeeded : t.ms = none) :
    Prefix base s t 1 (site.observation s t) := by
  have computes : step site.instruction s = t := by rw [encoded]; exact evaluated
  have stays : site.instruction.op ≠ .ret := by rw [encoded]; exact nonret
  exact prefix_endpoint atSite image pc bounded running succeeded computes stays

theorem retire_hash_multiply {s : Cpu} {base : Val} (site : Site)
    (atSite : siteAt site.offset = some site) (pc : s.rip = base + BitVec.ofNat 64 site.offset)
    (bounded : site.offset < 2 ^ 64) (encoded : site.instruction = multiplyInstr)
    (image : ImageLoaded base s.mem) (running : s.ms = none) :
    ∃ t trace, Prefix base s t 1 trace ∧ t.mem = s.mem ∧ t.ms = none ∧
      t.rip = s.rip + 6#64 ∧
      t.regs = s.regs.set .rax ((BitVec.ofNat 32 s.regs.rax.toNat * 0x1e35a7bd#32).zeroExtend 64) ∧
      DataTrace (fun _ => False) (fun _ => False) trace := by
  obtain ⟨t, computed, regs, mem, live, rip⟩ := multiply_witness s running
  have run := retireHashInstruction site multiplyInstr atSite pc bounded encoded (by intro bad; cases bad)
    image running computed live
  refine ⟨t, _, run, mem, live, rip, regs, ?_⟩
  apply DataTrace.observation
  unfold Site.dataAccesses
  rw [encoded]
  exact DataTrace.empty _ _

theorem retire_hash_shift {s : Cpu} {base : Val} (site : Site)
    (atSite : siteAt site.offset = some site) (pc : s.rip = base + BitVec.ofNat 64 site.offset)
    (bounded : site.offset < 2 ^ 64) (encoded : site.instruction = shiftInstr)
    (image : ImageLoaded base s.mem) (running : s.ms = none) (count : s.regs.rcx.toNat < 32)
    (data : BitVec 32) (value : s.regs.rax = data.zeroExtend 64) :
    ∃ t trace, Prefix base s t 1 trace ∧ t.mem = s.mem ∧ t.ms = none ∧
      t.rip = s.rip + 2#64 ∧ t.regs = s.regs.set .rax ((data >>> s.regs.rcx.toNat).zeroExtend 64) ∧
      DataTrace (fun _ => False) (fun _ => False) trace := by
  obtain ⟨t, computed, regs, mem, live, rip⟩ := shift_witness s running count data value
  have run := retireHashInstruction site shiftInstr atSite pc bounded encoded (by intro bad; cases bad)
    image running computed live
  refine ⟨t, _, run, mem, live, rip, regs, ?_⟩
  apply DataTrace.observation
  unfold Site.dataAccesses
  rw [encoded]
  exact DataTrace.empty _ _

end Snappy.CompressBlock.X86_64

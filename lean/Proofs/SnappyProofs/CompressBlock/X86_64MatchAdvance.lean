import SnappyProofs.CompressBlock.X86_64DataTrace
import SnappyProofs.CompressBlock.X86_64TailOps

namespace Snappy.CompressBlock.X86_64

open X86

def matchStepRegisters (regs : Regs) : Regs :=
  (regs.set .rdx (regs.rdx + 1)).set .r14 (regs.r14 + 1)

set_option linter.unusedSimpArgs false in
private theorem loopBack_eval (s : Cpu) (live : s.ms = none)
    (target : canonical (s.rip + 2#64 - 24#64) = true) :
    step ⟨.jmp (.rel (-24)), 2⟩ s = tableAt s (s.rip + 2#64 - 24#64) := by
  have negative : s.rip + 2#64 + 18446744073709551592#64 = s.rip + 2#64 - 24#64 := by bv_omega
  simp [step, Cpu.stopped, live, Op.lockIllegal, Cpu.setRip, Cpu.setRipChecked, negative, target, tableAt]

/-- A pair of equal bytes advances both positions and returns to the
end check without writing memory. -/
theorem advance_match {s : Cpu} {base : Val} (image : ImageLoaded base s.mem)
    (pc : s.rip = base + 338#64) (live : s.ms = none)
    (canonicalGuard : canonical (base + 322#64) = true) :
    ∃ t events, Prefix base s t 3 events ∧ t.rip = base + 322#64 ∧
      t.mem = s.mem ∧ t.ms = none ∧ t.regs = matchStepRegisters s.regs ∧
      DataTrace (fun _ => False) (fun _ => False) events := by
  let site0 : Site := ⟨338, [0x48, 0xff, 0xc2], nextSourceTail⟩
  let site1 : Site := ⟨341, [0x49, 0xff, 0xc6], ⟨.un .inc .q (.reg .r14), 3⟩⟩
  let site2 : Site := ⟨344, [0xeb, 0xe8], ⟨.jmp (.rel (-24)), 2⟩⟩
  let a := incrementRegister s .rdx
  let b := incrementRegister a .r14
  let t := tableAt b (base + 322#64)
  have i0 : siteAt site0.offset = some site0 := by decide +kernel
  have i1 : siteAt site1.offset = some site1 := by decide +kernel
  have i2 : siteAt site2.offset = some site2 := by decide +kernel
  have aPC : a.rip = base + 341#64 := by
    change s.rip + 3#64 = _
    rw [pc, BitVec.add_assoc]
    rfl
  have bPC : b.rip = base + 344#64 := by
    change a.rip + 3#64 = _
    rw [aPC, BitVec.add_assoc]
    rfl
  have target : b.rip + 2#64 - 24#64 = base + 322#64 := by
    rw [bPC]
    bv_omega
  have branch : step site2.instruction b = t := by
    change step ⟨.jmp (.rel (-24)), 2⟩ b = _
    rw [loopBack_eval b live (by rw [target]; exact canonicalGuard), target]
  have p0 := prefix_endpoint (s := s) (m := a) (site := site0) i0 image pc
    (by decide) live live (incRegister_eval s .rdx live) (by intro bad; cases bad)
  have p1 := prefix_endpoint (s := a) (m := b) (site := site1) i1 image aPC
    (by decide) live live (incRegister_eval a .r14 live) (by intro bad; cases bad)
  have p2 := prefix_endpoint (s := b) (m := t) (site := site2) i2 image bPC
    (by decide) live live branch (by intro bad; cases bad)
  exact ⟨t, _, p0.append (p1.append p2), rfl, rfl, live, rfl, (DataTrace.observation (DataTrace.empty _ _)).append
    ((DataTrace.observation (DataTrace.empty _ _)).append
    (DataTrace.observation (DataTrace.empty _ _)))⟩

end Snappy.CompressBlock.X86_64

import SnappyProofs.CompressBlock.X86_64DataTrace
import SnappyProofs.CompressBlock.X86_64TableSizing

namespace Snappy.CompressBlock.X86_64

open X86

/-- The match extension tests the source's end before loading either byte. -/
theorem match_guard {s : Cpu} {base : Val} (loaded : ImageLoaded base s.mem)
    (pc : s.rip = base + 322#64) (live : s.ms = none)
    (canonicalExit : canonical (base + 346#64) = true) :
    ∃ t events, Prefix base s t 2 events ∧ t.ms = none ∧ t.mem = s.mem ∧ t.regs = s.regs ∧
      t.rip = (base + if s.regs.r14.toNat < s.regs.r9.toNat then 327#64 else 346#64) ∧
      DataTrace (fun _ => False) (fun _ => False) events := by
  let cmpSite : Site := ⟨322, [0x4d, 0x39, 0xce], ⟨.bin .cmp .q (.reg .r14) (.reg .r9), 3⟩⟩
  let branchSite : Site := ⟨325, [0x73, 0x13], ⟨.jcc .ae 19, 2⟩⟩
  let tested := sizeCompareImm s .r14 s.regs.r9 3
  let final := tableAt tested (base + if s.regs.r14.toNat < s.regs.r9.toNat then 327#64 else 346#64)
  have i0 : siteAt cmpSite.offset = some cmpSite := by decide +kernel
  have i1 : siteAt branchSite.offset = some branchSite := by decide +kernel
  have testedPC : tested.rip = base + 325#64 := by
    change s.rip + 3#64 = _
    rw [pc, BitVec.add_assoc]
    rfl
  have branchTarget : tested.rip + 2#64 + 19#64 = base + 346#64 := by
    rw [testedPC, BitVec.add_assoc, BitVec.add_assoc]
    rfl
  have canon : canonical (tested.rip + BitVec.ofNat 64 2 + (19 : Val)) = true := by
    change canonical (tested.rip + 2#64 + 19#64) = true
    rw [branchTarget]
    exact canonicalExit
  have flag : tested.flags.cf = decide (s.regs.r14.toNat < s.regs.r9.toNat) := compareBorrow s .r14 s.regs.r9 3
  have next : step branchSite.instruction tested = final := by
    change step ⟨.jcc .ae 19, 2⟩ tested = _
    rw [aboveEqual_eval tested 19 2 live canon]
    simp only [final, flag, testedPC]
    by_cases before : s.regs.r14.toNat < s.regs.r9.toNat
    · simp [before, BitVec.add_assoc]
    · simp [before, BitVec.add_assoc]
  have p0 := prefix_endpoint (s := s) (m := tested) (site := cmpSite) i0 loaded pc
    (by decide) live live (compareReg_eval s .r14 .r9 3 live) (by intro bad; cases bad)
  have p1 := prefix_endpoint (s := tested) (m := final) (site := branchSite) i1 loaded testedPC
    (by decide) live live next (by intro bad; cases bad)
  exact ⟨final, _, p0.append p1, live, rfl, rfl, rfl, (DataTrace.observation (DataTrace.empty _ _)).append
    (DataTrace.observation (DataTrace.empty _ _))⟩

end Snappy.CompressBlock.X86_64

import SnappyProofs.CompressBlock.X86_64LargeDispatch
import SnappyProofs.CompressBlock.X86_64RegisterOps

namespace Snappy.CompressBlock.X86_64

open X86

theorem reset_search {s : Cpu} {base : Val} (image : ImageLoaded base s.mem)
    (pc : s.rip = base + 121#64) (live : s.ms = none) :
    ∃ t trace, Prefix base s t 2 trace ∧ t.rip = base + 129#64 ∧ t.mem = s.mem ∧ t.ms = none ∧
      t.regs = (s.regs.set .rbx 32).set .rbp s.regs.r14 ∧
      DataTrace (fun _ => False) (fun _ => False) trace := by
  let first : Site := ⟨121, [0xbb, 0x20, 0, 0, 0], ⟨.mov .d (.reg .rbx) (.imm 32), 5⟩⟩
  let second : Site := ⟨126, [0x4c, 0x89, 0xf5], ⟨.mov .q (.reg .rbp) (.reg .r14), 3⟩⟩
  let a := moveImmediate32 s .rbx 32 5
  let t := moveRegister a .rbp .r14 3
  have i0 : siteAt first.offset = some first := by decide +kernel
  have i1 : siteAt second.offset = some second := by decide +kernel
  have aPC : a.rip = base + 126#64 := by change s.rip + 5#64 = _; rw [pc, BitVec.add_assoc]; rfl
  have tPC : t.rip = base + 129#64 := by change a.rip + 3#64 = _; rw [aPC, BitVec.add_assoc]; rfl
  have p0 := prefix_endpoint (s := s) (m := a) (site := first) i0 image pc (by decide)
    live live (moveImmediate32_eval s .rbx 32 5 live) (by intro bad; cases bad)
  have p1 := prefix_endpoint (s := a) (m := t) (site := second) i1 image aPC (by decide)
    live live (moveRegister_eval a .rbp .r14 3 live) (by intro bad; cases bad)
  exact ⟨t, _, p0.append p1, tPC, rfl, live, rfl, (DataTrace.observation (DataTrace.empty _ _)).append
    (DataTrace.observation (DataTrace.empty _ _))⟩

end Snappy.CompressBlock.X86_64

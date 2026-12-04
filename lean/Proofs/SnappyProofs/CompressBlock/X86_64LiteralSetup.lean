import SnappyProofs.CompressBlock.X86_64LiteralGuard
import SnappyProofs.CompressBlock.X86_64RegisterOps
import SnappyProofs.CompressBlock.X86_64TailOps

namespace Snappy.CompressBlock.X86_64

open X86

private def literalMeasureSites (offset : Nat) : List Site :=
  [⟨offset, [0x4c, 0x89, 0xf0], ⟨.mov .q (.reg .rax) (.reg .r14), 3⟩⟩,
   ⟨offset + 3, [0x4c, 0x29, 0xe8], ⟨.bin .sub .q (.reg .rax) (.reg .r13), 3⟩⟩,
   ⟨offset + 6, [0x48, 0xff, 0xc8], advanceTail⟩]

def literalStartKnown (offset : Nat) : Prop := offset = 190 ∨ offset = 582 ∨ offset = 719

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem literalMeasureSites_exact {offset : Nat} (known : literalStartKnown offset) :
    ∀ site ∈ literalMeasureSites offset, siteAt site.offset = some site := by
  have checked (n : Nat) (all : (literalMeasureSites n).all
      (fun site => decide (siteAt site.offset = some site)) = true) :
      ∀ site ∈ literalMeasureSites n, siteAt site.offset = some site :=
    fun site h => of_decide_eq_true (List.all_eq_true.mp all site h)
  rcases known with rfl | rfl | rfl
  · exact checked 190 (by decide +kernel)
  · exact checked 582 (by decide +kernel)
  · exact checked 719 (by decide +kernel)

private theorem addPC {base old : Val} {offset : Nat} (n : Nat) (pc : old = base + BitVec.ofNat 64 offset) :
    old + BitVec.ofNat 64 n = base + BitVec.ofNat 64 (offset + n) := by
  rw [pc, BitVec.add_assoc, BitVec.ofNat_add_ofNat]

theorem literal_measure {s : Cpu} {base : Val} {offset : Nat} (known : literalStartKnown offset)
    (image : ImageLoaded base s.mem) (pc : s.rip = base + BitVec.ofNat 64 offset) (live : s.ms = none) :
    ∃ t trace, Prefix base s t 3 trace ∧ t.rip = base + BitVec.ofNat 64 (offset + 9) ∧
      t.ms = none ∧ t.mem = s.mem ∧ t.regs = s.regs.set .rax (s.regs.r14 - s.regs.r13 - 1) ∧
      DataTrace (fun _ => False) (fun _ => False) trace := by
  let first : Site := ⟨offset, [0x4c, 0x89, 0xf0], ⟨.mov .q (.reg .rax) (.reg .r14), 3⟩⟩
  let second : Site := ⟨offset + 3, [0x4c, 0x29, 0xe8], ⟨.bin .sub .q (.reg .rax) (.reg .r13), 3⟩⟩
  let third : Site := ⟨offset + 6, [0x48, 0xff, 0xc8], advanceTail⟩
  let a := moveRegister s .rax .r14 3
  let b := subtractRegister a .rax s.regs.r13 3
  let t := decrementTailState b
  have i0 : siteAt first.offset = some first := literalMeasureSites_exact known first (by simp [literalMeasureSites, first])
  have i1 : siteAt second.offset = some second :=
    literalMeasureSites_exact known second (by simp [literalMeasureSites, second])
  have i2 : siteAt third.offset = some third := literalMeasureSites_exact known third (by simp [literalMeasureSites, third])
  have room : offset + 6 < 2 ^ 64 := by rcases known with rfl | rfl | rfl <;> decide
  have aPC : a.rip = base + BitVec.ofNat 64 (offset + 3) := addPC 3 pc
  have bPC : b.rip = base + BitVec.ofNat 64 (offset + 6) := addPC 3 aPC
  have tPC : t.rip = base + BitVec.ofNat 64 (offset + 9) := addPC 3 bPC
  have p0 := prefix_endpoint (s := s) (m := a) (site := first) i0 image pc
    (by change offset < 2 ^ 64; omega) live live (moveRegister_eval s .rax .r14 3 live) (by intro bad; cases bad)
  have p1 := prefix_endpoint (s := a) (m := b) (site := second) i1 image aPC
    (by change offset + 3 < 2 ^ 64; omega) live live (subtractReg_eval a .rax .r13 3 live) (by intro bad; cases bad)
  have p2 := prefix_endpoint (s := b) (m := t) (site := third) i2 image bPC room live live
    (decrementTail_eval b live) (by intro bad; cases bad)
  exact ⟨t, _, p0.append (p1.append p2), tPC, live, rfl, rfl, (DataTrace.observation (DataTrace.empty _ _)).append
    ((DataTrace.observation (DataTrace.empty _ _)).append (DataTrace.observation (DataTrace.empty _ _)))⟩

def literalLoadOffset : Nat → Prop := fun offset => offset = 255 ∨ offset = 647 ∨ offset = 784

def literalPayloadAddress : Instr := ⟨.lea .q .rdx {base := some .r8, index := some .r13}, 4⟩

def afterPayloadAddress (s : Cpu) : Cpu :=
  { s with regs := s.regs.set .rdx (s.regs.r8 + s.regs.r13), rip := s.rip + 4#64 }

set_option linter.unusedSimpArgs false in
theorem literalPayloadAddress_eval (s : Cpu) (live : s.ms = none) :
    step literalPayloadAddress s = afterPayloadAddress s := by
  simp [literalPayloadAddress, afterPayloadAddress, step, Cpu.stopped, live, Op.lockIllegal, Cpu.setReg,
    Cpu.setRip, Ea.addr, Ea.offset, Scale.toVal, Regs.get, Value.writeView, Value.trunc_q]

private def literalPayloadSites (offset : Nat) : List Site :=
  [⟨offset, [0x48, 0xff, 0xc0], ⟨.un .inc .q (.reg .rax), 3⟩⟩,
   ⟨offset + 3, [0x4b, 0x8d, 0x14, 0x28], literalPayloadAddress⟩]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem literalPayloadSites_exact {offset : Nat} (known : literalLoadOffset offset) :
    ∀ site ∈ literalPayloadSites offset, siteAt site.offset = some site := by
  have checked (n : Nat) (all : (literalPayloadSites n).all
      (fun site => decide (siteAt site.offset = some site)) = true) :
      ∀ site ∈ literalPayloadSites n, siteAt site.offset = some site :=
    fun site h => of_decide_eq_true (List.all_eq_true.mp all site h)
  rcases known with rfl | rfl | rfl
  · exact checked 255 (by decide +kernel)
  · exact checked 647 (by decide +kernel)
  · exact checked 784 (by decide +kernel)

theorem literal_payload_setup {s : Cpu} {base : Val} {offset : Nat} (known : literalLoadOffset offset)
    (image : ImageLoaded base s.mem) (pc : s.rip = base + BitVec.ofNat 64 offset) (live : s.ms = none) :
    ∃ t trace, Prefix base s t 2 trace ∧ t.rip = base + BitVec.ofNat 64 (offset + 7) ∧
      t.ms = none ∧ t.mem = s.mem ∧ t.regs =
        (s.regs.set .rax (s.regs.rax + 1)).set .rdx (s.regs.r8 + s.regs.r13) ∧
      DataTrace (fun _ => False) (fun _ => False) trace := by
  let inc : Site := ⟨offset, [0x48, 0xff, 0xc0], ⟨.un .inc .q (.reg .rax), 3⟩⟩
  let lea : Site := ⟨offset + 3, [0x4b, 0x8d, 0x14, 0x28], literalPayloadAddress⟩
  let a := incrementRegister s .rax
  let t := afterPayloadAddress a
  have i0 : siteAt inc.offset = some inc := literalPayloadSites_exact known inc (by simp [literalPayloadSites, inc])
  have i1 : siteAt lea.offset = some lea := literalPayloadSites_exact known lea (by simp [literalPayloadSites, lea])
  have room : offset + 3 < 2 ^ 64 := by rcases known with rfl | rfl | rfl <;> decide
  have aPC : a.rip = base + BitVec.ofNat 64 (offset + 3) := addPC 3 pc
  have tPC : t.rip = base + BitVec.ofNat 64 (offset + 7) := addPC 4 aPC
  have p0 := prefix_endpoint (s := s) (m := a) (site := inc) i0 image pc
    (by change offset < 2 ^ 64; omega) live live (incRegister_eval s .rax live) (by intro bad; cases bad)
  have p1 := prefix_endpoint (s := a) (m := t) (site := lea) i1 image aPC room live live
    (literalPayloadAddress_eval a live) (by intro bad; cases bad)
  exact ⟨t, _, p0.append p1, tPC, live, rfl, rfl, (DataTrace.observation (DataTrace.empty _ _)).append
    (DataTrace.observation (DataTrace.empty _ _))⟩

end Snappy.CompressBlock.X86_64

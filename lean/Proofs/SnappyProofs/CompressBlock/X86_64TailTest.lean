import SnappyProofs.CompressBlock.X86_64DataTrace
import SnappyProofs.CompressBlock.X86_64TailOps
import SnappyProofs.CompressBlock.X86_64ReviewedSites

namespace Snappy.CompressBlock.X86_64

open X86

/-- Each literal expansion uses the same tail loop and local branch
displacements. The loop is anchored to its own linked offset. -/
def tailSites (offset : Nat) : List Site := [
  ⟨offset, [0x48, 0x85, 0xc0], testTail⟩,
  ⟨offset + 3, [0x74, 0x12], exitTail⟩,
  ⟨offset + 5, [0x44, 0x0f, 0xb6, 0x1a], loadTail⟩,
  ⟨offset + 9, [0x45, 0x88, 0x1a], storeTail⟩,
  ⟨offset + 12, [0x48, 0xff, 0xc2], nextSourceTail⟩,
  ⟨offset + 15, [0x49, 0xff, 0xc2], nextDestTail⟩,
  ⟨offset + 18, [0x48, 0xff, 0xc8], advanceTail⟩,
  ⟨offset + 21, [0xeb, 0xe9], repeatTail⟩
]

def TailLinked (offset : Nat) : Prop :=
  ∀ site ∈ tailSites offset, siteAt site.offset = some site

set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
private theorem checked_tail_sites :
    [288, 680, 817].all (fun offset =>
      (tailSites offset).all (fun site => decide (reviewedSites.find? (fun s => s.offset == site.offset) = some site))) = true := by
  decide +kernel

theorem linked_tail_sites {offset : Nat} (here : offset ∈ [288, 680, 817]) : TailLinked offset := by
  intro site present
  rw [siteAt_reviewed]
  have all := List.all_eq_true.mp checked_tail_sites offset here
  exact of_decide_eq_true (List.all_eq_true.mp all site present)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
theorem tail_test {base : Val} {offset : Nat} {s : Cpu}
    (linked : TailLinked offset) (inside : offset + 23 ≤ 864)
    (load : ImageLoaded base s.mem) (pc : s.rip = base + BitVec.ofNat 64 offset) (live : s.ms = none)
    (canonical : X86.canonical (base + BitVec.ofNat 64 (offset + 23)) = true) :
    ∃ final events, Prefix base s final 2 events ∧
      final.mem = s.mem ∧ final.regs = s.regs ∧ final.ms = none ∧
      final.rip = base + BitVec.ofNat 64 (offset + if s.regs.rax = 0 then 23 else 5) ∧
      DataTrace (fun _ => False) (fun _ => False) events := by
  let site0 : Site := ⟨offset, [0x48, 0x85, 0xc0], testTail⟩
  let site1 : Site := ⟨offset + 3, [0x74, 0x12], exitTail⟩
  let tested := step testTail s
  let final := tableAt tested (base + BitVec.ofNat 64 (offset + if s.regs.rax = 0 then 23 else 5))
  obtain ⟨registers, memory, alive, testedRip, flag⟩ := testTail_effect s live
  have site0Known : siteAt site0.offset = some site0 := linked site0 (by simp [site0, tailSites])
  have site1Known : siteAt site1.offset = some site1 := linked site1 (by simp [site1, tailSites])
  have testedPC : tested.rip = base + BitVec.ofNat 64 (offset + 3) := by
    rw [testedRip, pc, BitVec.add_assoc]
    change base + (BitVec.ofNat _ offset + BitVec.ofNat _ 3) = _
    rw [BitVec.ofNat_add_ofNat]
  have reachable : tested.rip + 2#64 + 18#64 = base + BitVec.ofNat 64 (offset + 23) := by
    rw [testedPC, BitVec.add_assoc, BitVec.add_assoc]
    change base + (BitVec.ofNat _ (offset + 3) + BitVec.ofNat _ 20) = _
    rw [BitVec.ofNat_add_ofNat]
  have short : tested.rip + 2#64 = base + BitVec.ofNat 64 (offset + 5) := by
    rw [testedPC, BitVec.add_assoc]
    change base + (BitVec.ofNat _ (offset + 3) + BitVec.ofNat _ 2) = _
    rw [BitVec.ofNat_add_ofNat]
  have branch : step exitTail tested = final := by
    rw [exitTail_eval tested alive (by rwa [reachable]), flag, reachable, short]
    by_cases empty : s.regs.rax = 0 <;> simp only [empty, decide_true, decide_false,
      Bool.false_eq_true, ite_true, ite_false, final]
  have loaded : ImageLoaded base tested.mem := by rwa [memory]
  have first := prefix_endpoint (s := s) (m := tested) (site := site0) site0Known load pc
    (by change offset < 2 ^ 64; omega) live alive rfl (by intro impossible; cases impossible)
  have second := prefix_endpoint (s := tested) (m := final) (site := site1) site1Known loaded testedPC
    (by change offset + 3 < 2 ^ 64; omega) alive alive branch (by intro impossible; cases impossible)
  exact ⟨final, _, first.append second, memory, registers, alive, rfl, (DataTrace.observation (DataTrace.empty _ _)).append
    (DataTrace.observation (DataTrace.empty _ _))⟩

end Snappy.CompressBlock.X86_64

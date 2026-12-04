import SnappyProofs.CompressBlock.X86_64DataTrace
import SnappyProofs.CompressBlock.X86_64WordOps
import SnappyProofs.CompressBlock.X86_64ReviewedSites

namespace Snappy.CompressBlock.X86_64

open X86

def wordSites (offset : Nat) : List Site := [
  ⟨offset, [0x48, 0x83, 0xf8, 8], testWordCopy⟩,
  ⟨offset + 4, [0x72, 0x14], skipToTail⟩,
  ⟨offset + 6, [0x4c, 0x8b, 0x1a], loadCopyWord⟩,
  ⟨offset + 9, [0x4d, 0x89, 0x1a], storeCopyWord⟩,
  ⟨offset + 12, [0x48, 0x83, 0xc2, 8], advanceSourceWord⟩,
  ⟨offset + 16, [0x49, 0x83, 0xc2, 8], advanceDestWord⟩,
  ⟨offset + 20, [0x48, 0x83, 0xe8, 8], decrementWords⟩,
  ⟨offset + 24, [0xeb, 0xe6], repeatWords⟩
]

def WordLinked (offset : Nat) : Prop :=
  ∀ site ∈ wordSites offset, siteAt site.offset = some site

set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
private theorem checked_word_sites :
    [262, 654, 791].all (fun offset =>
      (wordSites offset).all (fun site => decide (reviewedSites.find? (fun s => s.offset == site.offset) = some site))) = true := by
  decide +kernel

theorem linked_word_sites {offset : Nat} (here : offset ∈ [262, 654, 791]) : WordLinked offset := by
  intro site present
  rw [siteAt_reviewed]
  exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp checked_word_sites offset here) site present)

theorem addPC {base x : Val} {i n : Nat} (pc : x = base + BitVec.ofNat 64 i) :
    x + BitVec.ofNat 64 n = base + BitVec.ofNat 64 (i + n) := by
  rw [pc, BitVec.add_assoc, BitVec.ofNat_add_ofNat]

theorem word_test {base : Val} {offset : Nat} {s : Cpu}
    (linked : WordLinked offset) (inside : offset + 26 ≤ 864)
    (load : ImageLoaded base s.mem) (pc : s.rip = base + BitVec.ofNat 64 offset) (live : s.ms = none)
    (canonical : X86.canonical (base + BitVec.ofNat 64 (offset + 26)) = true) :
    ∃ final events, Prefix base s final 2 events ∧
      final.mem = s.mem ∧ final.regs = s.regs ∧ final.ms = none ∧
      final.rip = base + BitVec.ofNat 64 (offset + if s.regs.rax.toNat < 8 then 26 else 6) ∧
      DataTrace (fun _ => False) (fun _ => False) events := by
  let site0 : Site := ⟨offset, [0x48, 0x83, 0xf8, 8], testWordCopy⟩
  let site1 : Site := ⟨offset + 4, [0x72, 0x14], skipToTail⟩
  let tested := sizeCompareImm s .rax 8 4
  let final := tableAt tested (base + BitVec.ofNat 64 (offset + if s.regs.rax.toNat < 8 then 26 else 6))
  have flag : tested.flags.cf = decide (s.regs.rax.toNat < 8) := compareBorrow s .rax 8 4
  have i0 : siteAt site0.offset = some site0 := linked site0 (by simp [site0, wordSites])
  have i1 : siteAt site1.offset = some site1 := linked site1 (by simp [site1, wordSites])
  have testedPC : tested.rip = base + BitVec.ofNat 64 (offset + 4) := addPC (n := 4) pc
  have exitPC : tested.rip + 2#64 + 20#64 = base + BitVec.ofNat 64 (offset + 26) := by
    change tested.rip + BitVec.ofNat 64 2 + BitVec.ofNat 64 20 = _
    rw [addPC (n := 2) testedPC, BitVec.add_assoc, BitVec.ofNat_add_ofNat]
  have continuePC : tested.rip + 2#64 = base + BitVec.ofNat 64 (offset + 6) := addPC (n := 2) testedPC
  have targetCanonical : X86.canonical (tested.rip + 2#64 + 20#64) = true := by
    rw [exitPC]
    exact canonical
  have branch : step skipToTail tested = final := by
    rw [skipToTail_eval tested live targetCanonical, flag, exitPC, continuePC]
    by_cases few : s.regs.rax.toNat < 8 <;> simp only [few, decide_true, decide_false,
      Bool.false_eq_true, ite_true, ite_false, final]
  have p0 := prefix_endpoint (s := s) (m := tested) (site := site0) i0 load pc
    (by change offset < 2 ^ 64; omega) live live (compareImm_eval s .rax 8 4 live) (by intro bad; cases bad)
  have p1 := prefix_endpoint (s := tested) (m := final) (site := site1) i1 load testedPC
    (by change offset + 4 < 2 ^ 64; omega) live live branch (by intro bad; cases bad)
  exact ⟨final, _, p0.append p1, rfl, rfl, live, rfl, (DataTrace.observation (DataTrace.empty _ _)).append
    (DataTrace.observation (DataTrace.empty _ _))⟩

end Snappy.CompressBlock.X86_64

import SnappyProofs.FrameCompress.X86_64VarintSteps

namespace Snappy.FrameCompress.X86_64

open X86
open Snappy.CompressBlock.X86_64
  (sizeCompareImm compareImm_eval compareBorrow testTail testTail_effect)
open Snappy.ReadLength.X86_64 (Access)

inductive CopyKind where
  | compressed
  | uncompressed

def CopyKind.wordTop : CopyKind → Nat
  | .compressed => 293
  | .uncompressed => 373

def atOffset (base : Val) (n : Nat) : Val := base + BitVec.ofNat 64 n

theorem atOffset_add (base : Val) (i j : Nat) :
    atOffset base i + BitVec.ofNat 64 j = atOffset base (i + j) := by
  simp only [atOffset, BitVec.add_assoc, BitVec.ofNat_add_ofNat]

def CopyKind.tailTop (kind : CopyKind) : Nat := kind.wordTop + 27

def gateAccess (base : Val) (top width : Nat) : List (List Access) :=
  [[⟨.fetch, atOffset base top, width⟩], [⟨.fetch, atOffset base (top + width), 2⟩]]

structure CopyGate (base : Val) (before after : Cpu) (target : Nat) : Prop where
  pc : after.rip = atOffset base target
  live : after.ms = none
  regs : after.regs = before.regs
  memory : after.mem = before.mem

set_option maxRecDepth 32768 in
theorem replay_copy_word_gate {base : Val} {s : Cpu} (kind : CopyKind)
    (image : ImageLoaded base s.mem) (pc : s.rip = atOffset base kind.wordTop)
    (live : s.ms = none) (target : canonical (atOffset base kind.tailTop) = true) :
    ∃ finish, LocalPath base s finish (gateAccess base kind.wordTop 4) ∧
      CopyGate base s finish (if s.regs.rax.toNat < 8 then kind.tailTop else kind.wordTop + 6) := by
  let tested := sizeCompareImm s .rax 8#64 4
  let finish := tested.setRip (atOffset base (if s.regs.rax.toNat < 8 then kind.tailTop else kind.wordTop + 6))
  have testedPC : tested.rip = atOffset base (kind.wordTop + 4) := by
    change s.rip + BitVec.ofNat 64 4 = _
    rw [pc, atOffset_add]
  have jump : tested.rip + 2#64 + 21#64 = atOffset base kind.tailTop := by
    rw [testedPC]
    change (atOffset base (kind.wordTop + 4) + BitVec.ofNat 64 2) + BitVec.ofNat 64 21 = _
    rw [atOffset_add, atOffset_add]
    simp [CopyKind.tailTop, Nat.add_assoc]
  have fall : tested.rip + 2#64 = atOffset base (kind.wordTop + 6) := by
    rw [testedPC]
    exact atOffset_add base _ 2
  have choice : Cc.b.eval tested.flags = decide (s.regs.rax.toNat < 8) := by
    simpa only [Cc.eval, Regs.get, show (8#64).toNat = 8 by decide] using compareBorrow s .rax 8#64 4
  have go : step ⟨.jcc .b 21#64, 2⟩ tested = finish := by
    rw [jump_if tested .b 21#64 2 live (by change canonical (tested.rip + 2#64 + 21#64) = true; rw [jump]; exact target)]
    change tested.setRip (if Cc.b.eval tested.flags then tested.rip + 2#64 + 21#64 else tested.rip + 2#64) = finish
    rw [choice, jump, fall]
    by_cases short : s.regs.rax.toNat < 8 <;> simp [finish, short]
  have firstSite : siteAt kind.wordTop =
    some ⟨kind.wordTop, [0x48,0x83,0xf8,8], ⟨.bin .cmp .q (.reg .rax) (.imm 8), 4⟩⟩ := by
    cases kind <;> decide +kernel
  have branchSite : siteAt (kind.wordTop + 4) =
    some ⟨kind.wordTop + 4, [0x72,0x15], ⟨.jcc .b 21, 2⟩⟩ := by
    cases kind <;> decide +kernel
  have first := LocalPath.atInstruction (before := s) (after := tested) firstSite image pc live
    (compareImm_eval s .rax 8#64 4 live) live
  have second := LocalPath.atInstruction (before := tested) (after := finish) branchSite image testedPC live go live
  refine ⟨finish, ?_, ⟨?_, live, rfl, rfl⟩⟩
  · simpa [gateAccess, observes, Snappy.ReadLength.X86_64.instrAccesses, pc, testedPC] using first.append second
  · by_cases short : s.regs.rax.toNat < 8 <;> simp [finish, short, Cpu.setRip]

set_option maxRecDepth 32768 in
theorem replay_copy_tail_gate {base : Val} {s : Cpu} (kind : CopyKind)
    (image : ImageLoaded base s.mem) (pc : s.rip = atOffset base kind.tailTop)
    (live : s.ms = none) (target : canonical (atOffset base (kind.tailTop + 22)) = true) :
    ∃ finish, LocalPath base s finish (gateAccess base kind.tailTop 3) ∧
      CopyGate base s finish (kind.tailTop + if s.regs.rax = 0 then 22 else 5) := by
  generalize testedEval : step testTail s = tested
  have testedFacts := testTail_effect s live
  dsimp only at testedFacts
  rw [testedEval] at testedFacts
  obtain ⟨regs, mem, testLive, testedRip, zero⟩ := testedFacts
  let finish := tested.setRip (atOffset base (kind.tailTop + if s.regs.rax = 0 then 22 else 5))
  have testedPC : tested.rip = atOffset base (kind.tailTop + 3) := by rw [testedRip, pc]; exact atOffset_add base _ 3
  have jump : tested.rip + 2#64 + 17#64 = atOffset base (kind.tailTop + 22) := by
    rw [testedPC]
    change (atOffset base (kind.tailTop + 3) + BitVec.ofNat 64 2) + BitVec.ofNat 64 17 = _
    rw [atOffset_add, atOffset_add]
  have fall : tested.rip + 2#64 = atOffset base (kind.tailTop + 5) := by
    rw [testedPC]
    exact atOffset_add base _ 2
  have choice : Cc.e.eval tested.flags = decide (s.regs.rax = 0) := zero
  have go : step ⟨.jcc .e 17#64, 2⟩ tested = finish := by
    rw [jump_if tested .e 17#64 2 testLive (by change canonical (tested.rip + 2#64 + 17#64) = true; rw [jump]; exact target)]
    change tested.setRip (if Cc.e.eval tested.flags then tested.rip + 2#64 + 17#64 else tested.rip + 2#64) = finish
    rw [choice, jump, fall]
    simp only [decide_eq_true_eq, finish]
    split <;> rfl
  have firstSite : siteAt kind.tailTop =
    some ⟨kind.tailTop, [0x48,0x85,0xc0], testTail⟩ := by
    cases kind <;> decide +kernel
  have branchSite : siteAt (kind.tailTop + 3) =
    some ⟨kind.tailTop + 3, [0x74,0x11], ⟨.jcc .e 17, 2⟩⟩ := by
    cases kind <;> decide +kernel
  have first := LocalPath.atInstruction (before := s) (after := tested) firstSite image pc live testedEval testLive
  have second := LocalPath.atInstruction (before := tested) (after := finish) branchSite (mem.symm ▸ image)
    testedPC testLive go testLive
  refine ⟨finish, ?_, ⟨rfl, testLive, regs, mem⟩⟩
  simpa [gateAccess, observes, Snappy.ReadLength.X86_64.instrAccesses, testTail, pc, testedPC] using first.append second

end Snappy.FrameCompress.X86_64

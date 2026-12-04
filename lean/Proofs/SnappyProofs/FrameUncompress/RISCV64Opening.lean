import SnappyProofs.FrameUncompress.RISCV64StartLoop
import SnappyProofs.FrameUncompress.RISCV64Saved
import SnappyProofs.FrameUncompress.RISCV64LoopInvariant
import SnappyProofs.FrameUncompress.RISCV64OpeningOwnership

noncomputable section

namespace Snappy.FrameUncompress.RISCV64

open SnappyProofs.RISCV64Scalar
open Snappy.ReadLength.RISCV64 (Event site)
open Snappy.UncompressBlock.RISCV64 (PreservedRegister)

def openingTrace (p : Placement) : List Event :=
  frameEvents p ++ argumentEvents p ++ capacityEvents p ++
    if p.capacity < 24 + p.length then [] else [site p.code 58 2, site p.code 60 2]

structure CapacityRefused (start : Invocation) (after : Cursor start) : Prop where
  pc : after.cpu.pc = start.place.code + 450#64
  sp : after.cpu.reg 2 = start.place.stack
  saved : FrameSaved start after.memory
  kept : KeptOutsideFrame start after.cpu
  capacity : after.memory.read64 start.place.output = start.memory.read64 start.place.output

def OpeningState (start : Invocation) (after : Cursor start) : Prop :=
  if start.place.capacity < 24 + start.place.length then CapacityRefused start after
  else LoopReady start after 0 ByteArray.empty

private theorem untouchedA (r : Reg) (kept : PreservedRegister r) (sp : r ≠ 2) (notSlot : r ∉ preservedWords) :
    r ≠ 5 ∧ r ≠ 6 ∧ r ≠ 9 ∧ r ≠ 18 ∧ r ≠ 19 ∧ r ≠ 20 ∧ r ≠ 21 ∧ r ≠ 22 ∧ r ≠ 23 :=
  (by decide +kernel : ∀ r, PreservedRegister r → r ≠ 2 → r ∉ preservedWords →
    r ≠ 5 ∧ r ≠ 6 ∧ r ≠ 9 ∧ r ≠ 18 ∧ r ≠ 19 ∧ r ≠ 20 ∧ r ≠ 21 ∧ r ≠ 22 ∧ r ≠ 23)
      r kept sp notSlot

theorem openingReplay {start : Invocation} (entry : Entry start) :
    ∃ after : Cursor start, Path start.place.code (openingTrace start.place) start.machine after.machine ∧
      OpeningState start after := by
  obtain ⟨begin, head, args, frame, beginKeeps⟩ := beginReplay entry
  obtain ⟨tested, test, pc, memory, regs⟩ := capacityReplay entry begin args
  have testedFrame := memory.trans frame
  have testedSaved : FrameSaved start tested.memory := testedFrame.symm ▸ frameSaved start
  have cap : tested.memory.read64 start.place.output = start.memory.read64 start.place.output := by
    rw [testedFrame, frameKeepsCapacity entry 9 (by decide)]
  have keeps : KeptOutsideFrame start tested.cpu := by
    intro r saved ns other
    obtain ⟨n5, n6, n9, n18, n19, n20, n21, _, _⟩ := untouchedA r saved ns other
    rw [regs r n5 n6, beginKeeps r ns n5 n9 n18 n19 n20 n21]
  by_cases refused : start.place.capacity < 24 + start.place.length
  · have readyPC : tested.cpu.pc = start.place.code + 450#64 := by simpa [capacityPC, refused] using pc
    have sp : tested.cpu.reg 2 = start.place.stack :=
      (regs 2 (by decide) (by decide)).trans args.stack
    refine ⟨tested, ?_, ?_⟩
    · simpa only [openingTrace, ite_eq_left refused, List.append_nil, List.append_assoc] using head.append test
    · rw [OpeningState, ite_eq_left refused]
      exact ⟨readyPC, sp, testedSaved, keeps, cap⟩
  · have enough : 24 + start.place.length ≤ start.place.capacity := by omega
    obtain ⟨after, initialized, loop, same, preserved⟩ := acceptedLoop entry begin tested args pc regs enough
    have still : KeptOutsideFrame start after.cpu := by
      apply keeps.update
      intro r saved sp other
      obtain ⟨_, _, _, _, _, _, _, n22, n23⟩ := untouchedA r saved sp other
      exact preserved r n22 n23
    refine ⟨after, ?_, ?_⟩
    · simpa only [openingTrace, ite_eq_right refused, List.append_assoc] using (head.append test).append initialized
    · rw [OpeningState, ite_eq_right refused]
      exact ⟨loop, same.symm ▸ testedSaved, still, same.symm ▸ cap, enough, fun _ invalid => False.elim (Nat.not_lt_zero _ invalid)⟩

theorem openingOwned {start : Invocation} (entry : Entry start) :
    Owned start.place [] (openingTrace start.place) := by
  unfold openingTrace
  apply Owned.append (Owned.append (Owned.append (prologueOwned entry []) (argumentsOwned entry _)) (capacityOwned entry _))
  split
  · exact ⟨fun _ empty => False.elim (List.not_mem_nil empty), trivial⟩
  · exact Owned.cons (wrapperFetch entry _ (by decide)) (wrapperFetch entry _ (by decide))

end Snappy.FrameUncompress.RISCV64

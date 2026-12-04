import SnappyProofs.FrameUncompress.RISCV64Arguments

noncomputable section

namespace Snappy.FrameUncompress.RISCV64

open LeanRV64D LeanRV64D.Functions SnappyProofs.RISCV64Scalar SnappyProofs.ARM64Memory
open Snappy.ReadLength.RISCV64 (containsOffset separatedPoint)
open Snappy.GetUncompressedLength.RISCV64 (containedAt)

theorem frameKeepsCapacity {start : Invocation} (entry : Entry start) (count : Nat) (fits : count ≤ 9) :
    (frameMemory start count).read64 start.place.output = start.memory.read64 start.place.output := by
  induction count with
  | zero => rfl
  | succ count prior =>
    unfold frameMemory
    rw [List.range_succ, List.foldl_append]
    change ((frameMemory start count).write64 (start.place.stack + BitVec.ofNat 64 (8 * count))
      (start.view.reg preservedWords[count]!)).read64 start.place.output = _
    rw [← prior (by omega)]
    apply write64_read64_outside
    intro i hi j hj same
    have frameMember : start.place.frame ∈ start.place.mutable := by simp [Placement.mutable]
    have outputMember : start.place.outputBytes ∈ start.place.mutable := by simp [Placement.mutable]
    have apart := (List.pairwise_cons.mp entry.mutableSeparate).1 start.place.outputBytes (by simp)
    have frameOk := entryMutable entry frameMember
    have outputOk := entryMutable entry outputMember
    have stackSlot := containsOffset frameOk (offset := 8 * count) (width := 8) (by change _ ≤ 128; omega) (by decide)
    have capacitySlot := containsOffset outputOk (offset := 0) (width := 8) (Nat.le_max_left _ _) (by decide)
    have capacitySlot' : start.place.outputBytes.contains start.place.output 8 := by
      change start.place.outputBytes.contains (start.place.output + 0#64) 8 at capacitySlot
      simpa only [BitVec.add_zero] using capacitySlot
    have stackByte := (containedAt frameOk stackSlot hj).2
    have outputByte := (containedAt outputOk capacitySlot' hi).2
    change start.place.frame.contains
      (start.place.stack + BitVec.ofNat 64 (8 * count) + BitVec.ofNat 64 j) 1 at stackByte
    exact separatedPoint apart stackByte (same ▸ outputByte)

theorem beginReplay {start : Invocation} (entry : Entry start) : ∃ final : Cursor start,
    Path start.place.code (frameEvents start.place ++ argumentEvents start.place) start.machine final.machine ∧
      Arguments start final.cpu ∧ final.memory = frameMemory start 9 ∧
      ∀ r : Reg, r ≠ 2 → r ≠ 5 → r ≠ 9 → r ≠ 18 → r ≠ 19 → r ≠ 20 → r ≠ 21 →
        final.cpu.reg r = start.view.reg r := by
  obtain ⟨prepared, frame, cpu, memory⟩ := frameReplay entry
  have atArgs : prepared.cpu.pc = start.place.code + 20#64 := by
    rw [cpu]
    change start.view.pc + 20#64 = _
    rw [entry.pc]
  have stack : prepared.cpu.reg 2 = start.place.stack := by rw [cpu]; rfl
  have input : prepared.cpu.reg 10 = start.place.input := by rw [cpu]; exact entry.inputArg
  have wanted : prepared.cpu.reg 11 = start.place.wanted := by rw [cpu]; exact entry.wantedArg
  have output : prepared.cpu.reg 12 = start.place.output := by rw [cpu]; exact entry.outputArg
  have consumed : prepared.cpu.reg 13 = start.place.consumed := by rw [cpu]; exact entry.consumedArg
  have capacity : prepared.memory.read64 start.place.output = start.memory.read64 start.place.output :=
    memory.symm ▸ frameKeepsCapacity entry 9 (by decide)
  obtain ⟨final, ran, arguments, sameMemory, keeps⟩ := replayArgumentRows entry prepared atArgs stack input wanted output consumed capacity
  refine ⟨final, frame.append ran, arguments, sameMemory.trans memory, ?_⟩
  intro r h2 h5 h9 h18 h19 h20 h21
  rw [keeps r h5 h9 h18 h19 h20 h21, cpu]
  change (start.view.put 2 start.place.stack).reg r = _
  rw [reg_put, ite_eq_right h2]
  split
  · rename_i zero
    subst r
    exact (reg_zero start.view).symm
  · rfl

end Snappy.FrameUncompress.RISCV64

import SnappyProofs.GetUncompressedLength.RISCV64Prologue

noncomputable section

namespace Snappy.GetUncompressedLength.RISCV64

open SnappyProofs.RISCV64Scalar SnappyProofs.ARM64Memory

theorem frameMemory_next (start : Invocation) (count : Nat) :
    frameMemory start (count + 1) = (frameMemory start count).write64 (start.place.stackAt (8 * count))
      (start.view.reg preservedWords[count]!) := by
  unfold frameMemory
  rw [List.range_succ, List.foldl_append]
  rfl

theorem stackSlotRead (p : Placement) (memory : Memory) (index stored : Nat) (value : Addr)
    (indexBound : index < 14) (storedBound : stored < 14) :
    (memory.write64 (p.stackAt (8 * stored)) value).read64 (p.stackAt (8 * index)) =
      if index = stored then value else memory.read64 (p.stackAt (8 * index)) := by
  unfold Placement.stackAt
  rw [write64_read64_slot memory p.stack.base value (8 * index) (8 * stored)
    (by omega) (by omega) (by omega) (by omega)]
  by_cases same : index = stored
  · subst stored
    simp
  · have off : 8 * index ≠ 8 * stored := by omega
    rw [ite_eq_right same, ite_eq_right off]

theorem frameWord (start : Invocation) {count : Nat} (countBound : count ≤ 9) {index : Nat} (indexBound : index < 14) :
    (frameMemory start count).read64 (start.place.stackAt (8 * index)) =
      if index < count then start.view.reg preservedWords[index]! else start.memory.read64 (start.place.stackAt (8 * index)) := by
  induction count with
  | zero => simp [frameMemory]
  | succ count ih =>
    rw [frameMemory_next, stackSlotRead start.place _ index count _ indexBound (by omega)]
    by_cases equal : index = count
    · subst count
      simp
    · rw [ite_eq_right equal, ih (by omega)]
      have inside : index < count + 1 ↔ index < count := by omega
      simp only [inside]

def FrameSaved (start : Invocation) (memory : Memory) : Prop :=
  ∀ i < 9, memory.read64 (start.place.stackAt (8 * i)) = start.view.reg preservedWords[i]!

theorem frameSaved (start : Invocation) : FrameSaved start (frameMemory start 9) := by
  intro i small
  rw [frameWord start (by decide) (by omega), ite_eq_left small]

theorem FrameSaved.writeLocal {start : Invocation} {memory : Memory} (saved : FrameSaved start memory)
    {slot : Nat} (scratch : 9 ≤ slot) (fits : slot < 14) (value : Addr) :
    FrameSaved start (memory.write64 (start.place.stackAt (8 * slot)) value) := by
  intro i small
  rw [stackSlotRead start.place memory i slot value (by omega) fits, ite_eq_right (by omega)]
  exact saved i small

end Snappy.GetUncompressedLength.RISCV64

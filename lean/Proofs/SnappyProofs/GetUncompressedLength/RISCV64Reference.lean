import SnappyProofs.GetUncompressedLength.RISCV64Complete
import SnappyProofs.GetUncompressedLength.Reference

noncomputable section

namespace Snappy.GetUncompressedLength.RISCV64

open LeanRV64D SnappyProofs.RISCV64Scalar SnappyProofs.ARM64Memory
open Snappy.ReadLength.RISCV64 (Region separatedPoint)

theorem publicReadLength {left right : Invocation} (view : PublicEq left right) :
    SnappyReference.readLength left.place.bytes = SnappyReference.readLength right.place.bytes := by
  obtain ⟨_, _, _, _, _, _, preamble, _⟩ := view
  rw [← Snappy.ReadLength.reference_take_five left.place.bytes, preamble, Snappy.ReadLength.reference_take_five]

private theorem outputMapped {start : Invocation} (entry : Entry start) {i : Nat} (inside : i < 8) :
    (start.memory.perm (start.place.output.base + BitVec.ofNat 64 i)).isSome = true := by
  have width : i + (1 + (7 - i)) = 8 := by omega
  have grants : start.memory.canWrite start.place.output.base (i + (1 + (7 - i))) = true := by
    rw [width]
    exact entry.outputWrite
  have allowed := scanPerm (check := fun p => p.w && !p.x) i 1 (7 - i) grants
  simp only [Arm64.Memory.allPerm, Bool.and_true, Bool.and_eq_true] at allowed
  cases perm : start.memory.perm (start.place.output.base + BitVec.ofNat 64 i) with
  | none => rw [perm] at allowed; exact False.elim (by simpa using allowed.1)
  | some p => rfl

private theorem read8_write8 (m : Memory) (dest a : Addr) (byte : BitVec 8) :
    (m.write8 dest byte).read8 a = if a = dest then byte else m.read8 a := by
  by_cases same : a = dest <;> simp [Arm64.Memory.read8, Arm64.Memory.write8, same]

private theorem storedByte (m : Memory) (dest value : Addr) {i : Nat} (inside : i < 8) :
    (m.write64 dest value).read8 (dest + BitVec.ofNat 64 i) = (value >>> (8 * i)).setWidth 8 := by
  rw [BitVec.setWidth_ushiftRight_eq_extractLsb]
  have cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp (config := { decide := true }) [Arm64.Memory.write64, read8_write8, BitVec.add_right_inj]

private theorem outputIndex {start : Invocation} (entry : Entry start) {i : Nat} (inside : i < 8) :
    (start.place.output.base + BitVec.ofNat 64 i).toNat = start.place.output.base.toNat + i :=
  byteOffsetNat (entry.valid start.place.output (by simp)) (by have := entry.outputSize; omega)

private theorem outputAddress {start : Invocation} {a : Addr} (inside : start.place.outputWord.contains a 1) :
    ∃ i < 8, a = start.place.output.base + BitVec.ofNat 64 i := by
  change start.place.output.base.toNat ≤ a.toNat ∧ a.toNat + 1 ≤ start.place.output.base.toNat + 8 at inside
  let i := a.toNat - start.place.output.base.toNat
  have small : i < 8 := by dsimp [i]; omega
  refine ⟨i, small, ?_⟩
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i < 2 ^ 64)]
  have add : start.place.output.base.toNat + i = a.toNat := by dsimp [i]; omega
  rw [add, Nat.mod_eq_of_lt a.isLt]

theorem referenceOption (start : Invocation) :
    (SnappyReference.getUncompressedLength ⟨start.place.bytes.toArray⟩).toOption =
      (SnappyReference.readLength start.place.bytes).map Prod.fst := by
  simpa only [EthLib.Base.toList_eq_data_toList, List.toList_toArray] using
    Snappy.GetUncompressedLength.reference_length ⟨start.place.bytes.toArray⟩

theorem completeReference {start : Invocation} (entry : Entry start) {ready decoded final : Cursor start} {steps trace}
    (finished : Completed start ready decoded final steps trace) : ResultPost start (finalInvocation start final) := by
  have model := referenceOption start
  have value : readGpr final.machine 10#5 = some (readerStatus start) :=
    (final.registers.gprs 10#5).trans (congrArg some finished.status)
  unfold ResultPost
  cases result : SnappyReference.readLength start.place.bytes with
  | none =>
    have status : readGpr final.machine 10 = some 2#64 := by simpa [readerStatus, result] using value
    cases ref : SnappyReference.getUncompressedLength ⟨start.place.bytes.toArray⟩ with
    | ok length => simp [ref, result, Except.toOption] at model
    | error error =>
      refine ⟨status, ?_⟩
      intro address inside
      have outsideStack : ¬start.place.stack.contains address 1 :=
        fun owned => separatedPoint (entry.stackSeparate start.place.output (by simp)) owned inside
      by_cases word : start.place.outputWord.contains address 1
      · obtain ⟨i, small, rfl⟩ := outputAddress word
        have mapped := outputMapped entry small
        have memory : final.memory.cells (start.place.output.base + BitVec.ofNat 64 i) =
            start.memory.cells (start.place.output.base + BitVec.ofNat 64 i) := by
          rw [finished.memory, publishedMemory, result, readerResultMemory, result]
          exact beforeReaderMemoryOutside entry outsideStack
        have finalMapped : (final.memory.perm (start.place.output.base + BitVec.ofNat 64 i)).isSome = true := by
          simpa only [Arm64.Memory.perm, Arm64.Memory.rawPerm, memory] using mapped
        change final.machine.mem.get? (start.place.output.base + BitVec.ofNat 64 i).toNat =
          start.machine.mem.get? (start.place.output.base + BitVec.ofNat 64 i).toNat
        rw [final.ram _ finalMapped, entry.ram _ mapped]
        simp only [Arm64.Memory.read8, memory]
      · exact final.raw address (fun either => either.elim outsideStack word)
  | some pair =>
    obtain ⟨length, used⟩ := pair
    have status : readGpr final.machine 10 = some 0#64 := by simpa [readerStatus, result] using value
    cases ref : SnappyReference.getUncompressedLength ⟨start.place.bytes.toArray⟩ with
    | error error => simp [ref, result, Except.toOption] at model
    | ok answer =>
      have same : answer = length := by simpa [ref, result, Except.toOption] using model
      subst answer
      refine ⟨status, ?_⟩
      intro i small
      let address := start.place.output.base + BitVec.ofNat 64 i
      have original := outputMapped entry small
      have lengthWritten : final.memory = (readerResultMemory start).write64 start.place.output.base (BitVec.ofNat 64 length) := by
        rw [finished.memory, publishedMemory, result]
      have unchanged := write64_perm (readerResultMemory start) start.place.output.base address (BitVec.ofNat 64 length)
      have outsideStack : ¬start.place.stack.contains address 1 := by
        have own := (containedAt (entry.valid start.place.output (by simp))
          (outputWordInside entry (outputWordOwned start.place)) small).2
        exact fun bad => separatedPoint (entry.stackSeparate start.place.output (by simp)) bad own
      have cells := (resultCells entry outsideStack).trans (beforeReaderMemoryOutside entry outsideStack)
      have mapped : (final.memory.perm address).isSome = true := by
        rw [lengthWritten, unchanged]
        simpa only [Arm64.Memory.perm, Arm64.Memory.rawPerm, cells] using original
      have bytes := final.ram address mapped
      rw [lengthWritten, storedByte _ _ _ small] at bytes
      rw [show address.toNat = start.place.output.base.toNat + i from outputIndex entry small] at bytes
      exact bytes

end Snappy.GetUncompressedLength.RISCV64

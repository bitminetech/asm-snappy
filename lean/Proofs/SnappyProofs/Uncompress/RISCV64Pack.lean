import SnappyProofs.Uncompress.RISCV64PackOutput
import SnappyProofs.Uncompress.RISCV64GuardResult

noncomputable section

namespace Snappy.Uncompress.RISCV64

open LeanRV64D LeanRV64D.Functions SnappyProofs.RISCV64Scalar SnappyProofs.ARM64Memory

private theorem readerSpanWords {start : Invocation} {n used : Nat}
    (ok : SnappyReference.readLength start.place.bytes = some (n, used)) :
    (readerResultMemory start).read64 (start.place.stackAt 80) = start.place.input.base ∧
    (readerResultMemory start).read64 (start.place.stackAt 88) = countWord start := by
  rw [readerResultMemory, ok]
  constructor
  · rw [stackSlotRead start.place _ 10 13 _ (by decide) (by decide),
      ite_eq_right (by decide : (10 : Nat) ≠ 13),
      stackSlotRead start.place _ 10 12 _ (by decide) (by decide), ite_eq_right (by decide : (10 : Nat) ≠ 12)]
    exact (localSpanWords start).1
  · rw [stackSlotRead start.place _ 11 13 _ (by decide) (by decide),
      ite_eq_right (by decide : (11 : Nat) ≠ 13),
      stackSlotRead start.place _ 11 12 _ (by decide) (by decide), ite_eq_right (by decide : (11 : Nat) ≠ 12)]
    exact (localSpanWords start).2.1

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 5000 in
private theorem packedWords {start : Invocation} (entry : Entry start) (first second : Cursor start) {n used : Nat}
    (ok : SnappyReference.readLength start.place.bytes = some (n, used))
    (inputMem : first.memory = readerResultMemory start)
    (consumed : first.cpu.reg 28#5 = BitVec.ofNat 64 used)
    (output : second.cpu.reg 9#5 = start.place.output)
    (declared : second.cpu.reg 7#5 = BitVec.ofNat 64 n)
    (packed : second.memory = sourceMemory start.place first.cpu first.memory) :
    let memory := outputMemory start.place second.cpu second.memory
    memory.read64 (start.place.stackAt 80) = (start.place.source used).base ∧
    memory.read64 (start.place.stackAt 88) = BitVec.ofNat 64 (start.place.source used).size ∧
    memory.read64 (start.place.stackAt 96) = (start.place.destination n).base ∧
    memory.read64 (start.place.stackAt 104) = BitVec.ofNat 64 n ∧ FrameSaved start memory := by
  dsimp only
  have source := readerSpanWords ok
  have kept := resultFrameSaved start
  have bounds := Snappy.ReadLength.reference_result_invariants ok
  have limit : used < 2 ^ 64 := by have := entry.inputSize; have := entry.inputEnd; omega
  have usedNat : (BitVec.ofNat 64 used).toNat = used := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt limit]
  have countNat : (countWord start).toNat = start.place.input.size := entry.count.trans entry.inputSize
  have count : countWord start - BitVec.ofNat 64 used = BitVec.ofNat 64 (start.place.input.size - used) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub_of_le (by
      change (BitVec.ofNat 64 used).toNat ≤ (countWord start).toNat
      rw [usedNat, countNat, ← entry.inputSize]
      exact bounds.2.2.2),
      countNat, usedNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
    have := entry.inputEnd
    omega
  let base := readerResultMemory start
  let ptr := (start.place.source used).base
  let len := BitVec.ofNat 64 (start.place.source used).size
  let dst := (start.place.destination n).base
  let size := BitVec.ofNat 64 n
  let withSource := (base.write64 (start.place.stackAt 80) ptr).write64 (start.place.stackAt 88) len
  have finalMem : outputMemory start.place second.cpu second.memory =
      (withSource.write64 (start.place.stackAt 96) dst).write64 (start.place.stackAt 104) size := by
    unfold outputMemory sourceMemory at *
    rw [packed, inputMem, (show first.cpu.reg 28 = _ from consumed),
      (show second.cpu.reg 9 = _ from output), (show second.cpu.reg 7 = _ from declared),
      source.1, source.2]
    dsimp only
    rw [count]
    rfl
  rw [finalMem]
  dsimp only [withSource]
  refine ⟨?_, ?_, ?_, write64_read64_same _ _ _, ?_⟩
  · rw [stackSlotRead start.place _ 10 13 _ (by decide) (by decide), ite_eq_right (by decide : (10 : Nat) ≠ 13),
      stackSlotRead start.place _ 10 12 _ (by decide) (by decide), ite_eq_right (by decide : (10 : Nat) ≠ 12),
      stackSlotRead start.place _ 10 11 _ (by decide) (by decide), ite_eq_right (by decide : (10 : Nat) ≠ 11)]
    exact write64_read64_same _ _ _
  · rw [stackSlotRead start.place _ 11 13 _ (by decide) (by decide), ite_eq_right (by decide : (11 : Nat) ≠ 13),
      stackSlotRead start.place _ 11 12 _ (by decide) (by decide), ite_eq_right (by decide : (11 : Nat) ≠ 12)]
    exact write64_read64_same _ _ _
  · rw [stackSlotRead start.place _ 12 13 _ (by decide) (by decide), ite_eq_right (by decide : (12 : Nat) ≠ 13)]
    exact write64_read64_same _ _ _
  · have one := kept.writeLocal (slot := 10) (by decide) (by decide) ptr
    have two := one.writeLocal (slot := 11) (by decide) (by decide) len
    have three := two.writeLocal (slot := 12) (by decide) (by decide) dst
    exact three.writeLocal (slot := 13) (by decide) (by decide) size

theorem packedCapacity {start : Invocation} (entry : Entry start) (a b c : Cursor start) (before : a.memory = readerResultMemory start)
    (source : b.memory = sourceMemory start.place a.cpu a.memory)
    (destination : c.memory = outputMemory start.place b.cpu b.memory) :
    c.memory.read64 start.place.output = start.memory.read64 start.place.output := by
  rw [← originalCapacity entry]
  apply read64_eq_of_cells
  intro i small
  have outside := capacityOutsideStack entry small
  rw [destination, outputMemory]
  rw [localWriteCells entry _ (by decide : 104 + 8 ≤ 112) _ outside,
    localWriteCells entry _ (by decide : 96 + 8 ≤ 112) _ outside, source, sourceMemory]
  rw [localWriteCells entry _ (by decide : 88 + 8 ≤ 112) _ outside,
    localWriteCells entry _ (by decide : 80 + 8 ≤ 112) _ outside, before]

theorem setupDecoder {start : Invocation} (entry : Entry start) (cursor : Cursor start) {n used : Nat}
    (pc : cursor.cpu.pc = start.place.code + 68#64) (sp : cursor.cpu.reg 2#5 = start.place.stack.base)
    (parsed : SnappyReference.readLength start.place.bytes = some (n, used))
    (space : 24 + n ≤ start.place.capacity) (declared : cursor.cpu.reg 7#5 = BitVec.ofNat 64 n)
    (consumed : cursor.cpu.reg 28#5 = BitVec.ofNat 64 used) (output : cursor.cpu.reg 9#5 = start.place.output)
    (memory : cursor.memory = readerResultMemory start) :
    ∃ after : Cursor start, Path start.place.code (packSourceTrace start.place ++ packOutputTrace start.place)
      cursor.machine after.machine ∧ DecodeReady start after n used := by
  obtain ⟨mid, first, midPC, midRegs, midMem⟩ := packSource entry cursor pc sp
  have spMid := (midRegs 2 (by decide)).trans sp
  have outputMid := (midRegs 9 (by decide)).trans output
  have lenMid := (midRegs 7 (by decide)).trans declared
  obtain ⟨after, next, atDecoder, link, inputArg, outputArg, finishRegs, finishMemory⟩ := packOutput entry mid midPC spMid
  obtain ⟨inputPtr, inputLen, outputPtr, outputLen, saved⟩ :=
    packedWords entry cursor mid parsed memory consumed outputMid lenMid midMem
  refine ⟨after, first.append next, atDecoder, ?_, link, ?_, inputArg, outputArg, ?_, ?_, ?_, ?_, space,
    (Snappy.ReadLength.reference_result_invariants parsed).2.2.2, ?_, ?_⟩
  · exact (finishRegs 2 (by decide) (by decide) (by decide) (by decide)).trans spMid
  · exact (finishRegs 9 (by decide) (by decide) (by decide) (by decide)).trans outputMid
  · rw [finishMemory]; exact inputPtr
  · rw [finishMemory]; exact inputLen
  · rw [finishMemory]; exact outputPtr
  · rw [finishMemory]; exact outputLen
  · rwa [finishMemory]
  · exact packedCapacity entry cursor mid after memory midMem finishMemory

end Snappy.Uncompress.RISCV64

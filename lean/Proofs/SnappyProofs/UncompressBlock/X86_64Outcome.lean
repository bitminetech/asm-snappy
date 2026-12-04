import SnappyProofs.UncompressBlock.X86_64Expected

namespace Snappy.UncompressBlock.X86_64

open X86

private theorem read_span_words {left right : Cpu} {header : Val}
    (agreement : agreeOn (protectedRead left) left.mem right.mem)
    (owned : ∀ address, Region header 16 address → PublicRead left address)
    (displacement : Nat) (fits : displacement ≤ 8) :
    left.mem.readSize .q (header + BitVec.ofNat 64 displacement) =
      right.mem.readSize .q (header + BitVec.ofNat 64 displacement) := by
  apply Mem.readN_congr
  intro lane inside
  change lane < 8 at inside
  refine agreement _ (.inr (owned _ ⟨displacement + lane, by omega, ?_⟩))
  rw [BitVec.ofNat_add, BitVec.add_assoc]

theorem ProtectedEq.input_data {left right : CallState} (same : ProtectedEq left right) :
    sourceBase left.cpu = sourceBase right.cpu ∧ sourceSize left.cpu = sourceSize right.cpu ∧
    outputBase left.cpu = outputBase right.cpu ∧ outputSize left.cpu = outputSize right.cpu ∧
    sourceBytes left.cpu = sourceBytes right.cpu := by
  have src : sourceHeader left.cpu = sourceHeader right.cpu := by
    have eq := congrArg sourceHeader same.1
    exact eq
  have dst : outputHeader left.cpu = outputHeader right.cpu := by
    have eq := congrArg outputHeader same.1
    exact eq
  have sourceOwned : ∀ address, Region (sourceHeader left.cpu) 16 address → PublicRead left.cpu address :=
    fun _ contains => Or.inl contains
  have outputOwned : ∀ address, Region (outputHeader left.cpu) 16 address → PublicRead left.cpu address :=
    fun _ contains => Or.inr (Or.inl contains)
  have srcBase : sourceBase left.cpu = sourceBase right.cpu := by
    unfold sourceBase
    rw [← src]
    simpa using read_span_words same.2 sourceOwned 0 (by decide)
  have srcSize : sourceSize left.cpu = sourceSize right.cpu := by
    unfold sourceSize
    rw [← src]
    exact congrArg BitVec.toNat (read_span_words same.2 sourceOwned 8 (by decide))
  have dstBase : outputBase left.cpu = outputBase right.cpu := by
    unfold outputBase
    rw [← dst]
    simpa using read_span_words same.2 outputOwned 0 (by decide)
  have dstSize : outputSize left.cpu = outputSize right.cpu := by
    unfold outputSize
    rw [← dst]
    exact congrArg BitVec.toNat (read_span_words same.2 outputOwned 8 (by decide))
  refine ⟨srcBase, srcSize, dstBase, dstSize, ?_⟩
  unfold sourceBytes
  rw [← srcBase, ← srcSize]
  apply List.map_congr_left
  intro lane included
  rw [same.2 _ (.inr (.inr (.inr (.inl ⟨lane, List.mem_range.mp included, rfl⟩))))]

private theorem reference_exact_size {initial : Cpu} {bytes : ByteArray}
    (successful : reference initial = .ok bytes) : bytes.size = outputSize initial := by
  unfold reference SnappyReference.uncompressBlock at successful
  cases decode : EthLib.Networking.Snappy.decompressElements (outputSize initial)
      (sourceBytes initial) ByteArray.empty (sourceBytes initial).length with
  | error err =>
    rw [decode] at successful
    cases successful
  | ok result =>
    rw [decode] at successful
    change (if (result.size == outputSize initial) = true then Except.ok result
      else Except.error SnappyReference.Refusal.corrupt) = .ok bytes at successful
    split at successful
    · rename_i good
      exact congrArg ByteArray.size (Except.ok.inj successful).symm |>.trans (beq_iff_eq.mp good)
    · contradiction

private theorem exposed_size {initial : CallState} {final : Cpu}
    (entry : CallEntry initial) (start : final.regs.r9 = outputBase initial.cpu)
    (stop : final.regs.r10 = outputBase initial.cpu + BitVec.ofNat 64 (outputSize initial.cpu)) :
    exposedOutputSize final = outputSize initial.cpu := by
  unfold exposedOutputSize
  rw [stop, start, BitVec.add_comm (outputBase initial.cpu), BitVec.add_sub_cancel, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by have := entry.outputEnd; omega)]

theorem isolated_outcome {left right leftFinal rightFinal : CallState} {leftTrace rightTrace : List (List Access)}
    (entryA : CallEntry left) (entryB : CallEntry right) (input : ProtectedEq left right)
    (runA : Completed left leftFinal.cpu leftTrace) (runB : Completed right rightFinal.cpu rightTrace) :
    leftTrace = rightTrace ∧ outcomeEqual leftFinal rightFinal := by
  obtain ⟨traceEq, finalEq⟩ := isolated_trace entryA entryB input runA runB
  obtain ⟨_, _, sameBase, sameSize, source⟩ := input.input_data
  have status : leftFinal.cpu.regs.rax = rightFinal.cpu.regs.rax := by
    have eq := congrArg (fun cpu : Cpu => cpu.regs.rax) finalEq
    exact eq
  refine ⟨traceEq, status, ?_⟩
  intro success
  have rightSuccess := status.symm.trans success
  have resultA := completed_correct entryA runA
  have resultB := completed_correct entryB runB
  obtain ⟨baseA, endA⟩ := resultA.outputGeometry success
  obtain ⟨baseB, endB⟩ := resultB.outputGeometry rightSuccess
  have sizeA := exposed_size entryA baseA endA
  have sizeB := exposed_size entryB baseB endB
  have sameReference : reference left.cpu = reference right.cpu := by
    unfold reference
    rw [source, sameSize]
  have correspondenceA := resultA.output
  have correspondenceB := resultB.output
  rw [← sameReference] at correspondenceB
  cases result : reference left.cpu with
  | error reason =>
    rw [result] at correspondenceA
    simp [Corresponds, success] at correspondenceA
  | ok bytes =>
    have bytesSize := reference_exact_size result
    rw [result] at correspondenceA correspondenceB
    refine ⟨sizeA.trans (sameSize.trans sizeB.symm), baseA.trans (sameBase.trans baseB.symm), ?_⟩
    intro index valid
    rw [sizeA, ← bytesSize] at valid
    unfold exposedOutputBase
    rw [baseA, baseB]
    exact (correspondenceA.2 index valid).trans (correspondenceB.2 index valid).symm

end Snappy.UncompressBlock.X86_64

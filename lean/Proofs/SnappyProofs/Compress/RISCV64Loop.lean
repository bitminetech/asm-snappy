import SnappyProofs.Compress.RISCV64LoopState

noncomputable section

set_option maxRecDepth 8000
set_option maxHeartbeats 5000000

namespace Snappy.Compress.RISCV64

open SnappyProofs.RISCV64Scalar
open Snappy.ReadLength.RISCV64 (Event)

theorem outputBytes_extend (p : Placement) (encoded : List UInt8) (emitted : ByteArray) :
    outputBytes p (encoded ++ emitted.toList) = outputBytes p encoded ++ emitted.toList := by
  simp [outputBytes, List.append_assoc]

theorem chunkNext {start : Invocation} {raw : Encoder.Image} (entry : Entry raw start)
    {cur caller after : Cursor start} {processed : Nat} {encoded : List UInt8}
    {bytes : ByteArray} {trace : List Event} (allowed : ProducesOutput start.place)
    (more : processed < start.place.bytes.length) (before : LoopState start cur processed encoded)
    (part : ChunkStep start raw cur caller after processed (outputBytes start.place encoded).length bytes trace) :
    LoopState start after (processed + chunkSize start.place processed) (encoded ++ bytes.toList) := by
  let previous := outputBytes start.place encoded
  have prior : previous.length ≤ intermediateBudget processed := by
    simpa only [more, ite_true] using before.budget
  have countFits : processed + chunkSize start.place processed ≤ start.place.bytes.length := by
    unfold chunkSize
    omega
  have granted := chunkRoom prior before.within allowed.2.2
  have previousFits : previous.length < start.place.outputPayload.size := by
    change previous.length < start.place.outputCapacity - 24
    omega
  have newLength : (outputBytes start.place (encoded ++ bytes.toList)).length = previous.length + bytes.size := by
    rw [outputBytes_extend, List.length_append]
    simp [EthLib.Base.toList_eq_data_toList, previous]
  refine ⟨part.pc, part.registers, part.position, countFits, part.restored, ?_, ?_, ?_, ?_⟩
  · rw [newLength]
    exact part.cursor
  · intro i byte selected
    rw [outputBytes_extend] at selected
    by_cases past : i < previous.length
    · rw [List.getElem?_append_left past] at selected
      exact (chunkKeepsPrefix entry part part.packed allowed i past previousFits).trans (before.bytes i byte selected)
    · rw [List.getElem?_append_right (by omega : previous.length ≤ i)] at selected
      have write := chunkNewBytes part (i - previous.length) byte selected
      have index : previous.length + (i - previous.length) = i := by omega
      rwa [index] at write
  · have ⟨_, returned, _, _⟩ := part.callResult
    have attached := before.reference.snoc returned.reference
    change Chunks ((start.place.bytes.take processed).toByteArray ++
      ((start.place.bytes.drop processed).take (chunkSize start.place processed)).toByteArray)
      (encoded ++ bytes.toList) at attached
    rwa [inputPrefix_extend start.place processed (chunkSize start.place processed)] at attached
  · rw [newLength]
    split
    · rename_i remaining
      exact retainedBudget more prior part.bound remaining
    · rename_i done
      exact finalBudget (by omega) prior part.bound

theorem retirementBound_mono {a b : Nat} (small : a ≤ b) :
    Encoder.retirementBound a ≤ Encoder.retirementBound b := by
  unfold Encoder.retirementBound
  have first := Nat.mul_le_mul_left 80 small
  have second := Nat.mul_le_mul (Nat.add_le_add_left (Nat.mul_le_mul_left 100 small) 200) small
  omega

theorem loopExit {start : Invocation} {raw : Encoder.Image} (entry : Entry raw start)
    {cur : Cursor start} {encoded : List UInt8} (before : LoopState start cur start.place.bytes.length encoded) :
    ∃ after, LoopRun start raw cur start.place.bytes.length encoded
      [Snappy.ReadLength.RISCV64.site start.place.code 128 4] after encoded := by
  obtain ⟨finish, gate, pc, regs, memory⟩ := chunkSelect entry cur before.pc before.registers
    start.place.bytes.length before.position (Nat.le_refl _)
  refine ⟨finish, .done before gate ⟨?_, before.registers.retained (fun r _ => regs r), ?_, ?_, ?_, ?_, ?_⟩ (fun r _ => regs r)⟩
  · change finish.cpu.pc = start.place.code +
        (if start.place.bytes.length = start.place.bytes.length then 168#64 else 132#64) at pc
    simpa only [ite_true] using pc
  · rw [memory]
    exact before.frame
  · rw [memory]
    exact before.cursor
  · rw [memory]
    exact before.bytes
  · simpa only [List.take_length] using before.reference
  · simpa only [Nat.lt_irrefl, ite_false] using before.budget

theorem runChunkLoop {start : Invocation} {raw : Encoder.Image} (entry : Entry raw start)
    (layout : RawLayout raw) (verified : Encoder.Verified raw) (allowed : ProducesOutput start.place)
    (cur : Cursor start) (processed : Nat) (encoded : List UInt8) (before : LoopState start cur processed encoded) :
    ∃ finish serialized trace, LoopRun start raw cur processed encoded trace finish serialized ∧
      trace.length ≤ 1 + countChunks (start.place.bytes.length - processed) *
        (96 + Encoder.retirementBound 65536) := by
  generalize remainingEq : start.place.bytes.length - processed = remaining
  induction remaining using Nat.strongRecOn generalizing cur processed encoded with
  | ind remaining ih =>
    by_cases more : processed < start.place.bytes.length
    · have budget : (outputBytes start.place encoded).length ≤ intermediateBudget processed := by
        simpa only [more, ite_true] using before.budget
      obtain ⟨caller, next, bytes, inner, part⟩ := chunkStep entry layout verified cur before.pc before.registers
        processed (outputBytes start.place encoded).length before.position more budget allowed before.frame before.cursor
      let pos := processed + chunkSize start.place processed
      have positive := chunkSize_positive start.place processed more
      have smaller : start.place.bytes.length - pos < remaining := by
        unfold pos
        omega
      obtain ⟨finish, result, suffix, tailPath, tailBound⟩ := ih _ smaller next pos (encoded ++ bytes.toList)
        (chunkNext entry allowed more before part) rfl
      refine ⟨finish, result, _, .next before more part tailPath, ?_⟩
      have count := chunkCountDecreases (p := start.place) more
      change countChunks (start.place.bytes.length - pos) + 1 = _ at count
      rw [remainingEq] at count
      have body : inner.length ≤ Encoder.retirementBound 65536 :=
        Nat.le_trans part.traceBound (retirementBound_mono (Nat.min_le_right _ _))
      have localSteps : (chunkPrologue start.place processed).length + (chunkEpilogue start.place).length ≤ 96 := by
        by_cases h : start.place.bytes.length - processed < 65536 <;>
          simp [chunkPrologue, chunkEpilogue, chooseChunkTrace, chunkPackTrace, encoderSetupTrace, h]
      rw [← count, Nat.add_mul, Nat.one_mul]
      simp only [List.length_append]
      omega
    · have finish : start.place.bytes.length = processed := by
        have cap := before.within
        omega
      subst processed
      obtain ⟨after, done⟩ := loopExit entry before
      exact ⟨after, encoded, _, done, by simp⟩

end Snappy.Compress.RISCV64

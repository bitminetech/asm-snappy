import SnappyProofs.Compress.RISCV64Finish
import SnappyProofs.Compress.RISCV64PublicLoop

noncomputable section

set_option maxRecDepth 8000
set_option maxHeartbeats 6000000

namespace Snappy.Compress.RISCV64

open LeanRV64D SnappyProofs.RISCV64Scalar
open Snappy.ReadLength.RISCV64 (Event)
open EthLib.Networking.Snappy

structure SuccessExecution (start : Invocation) (raw : Encoder.Image) (after : Cursor start)
    (serialized : List UInt8) (trace : List Event) : Prop where
  path : Path raw start.place trace start.machine after.machine
  result : Finished start after serialized
  reference : Chunks start.place.bytes.toByteArray serialized
  size : (outputBytes start.place serialized).length ≤ SnappyReference.blockBound start.place.bytes.length
  bound : trace.length ≤ instructionBound start
  callLoop : ∃ head finish : Cursor start, ∃ loopTrace,
    LoopRun start raw head 0 [] loopTrace finish serialized ∧
    trace = startTrace start.place ++ prefixSchedule start.place ++ loopTrace ++ finishTrace start.place

theorem headerTrace_length (p : Placement) : (headerTrace p).length = 18 := by
  simp [headerTrace, prologueTrace, frontTrace]

theorem startTrace_length (p : Placement) : (startTrace p).length = 47 := by
  unfold startTrace sizingWindowTrace
  rw [List.length_append, List.length_append, headerTrace_length]
  change 47 = 47
  rfl

theorem refusalTrace_length (p : Placement) : (knownRefusalTrace p).length ≤ 64 := by
  unfold knownRefusalTrace
  rw [List.length_append, headerTrace_length]
  split
  · change 30 ≤ 64
    decide
  · rw [List.length_append]
    split
    · change 35 ≤ 64; decide
    · change 60 ≤ 64; decide

theorem scheduleVarint_length (p : Placement) (fuel size : Nat) (cursor : Addr) :
    (scheduleVarint p fuel size cursor).length ≤ 7 * fuel := by
  induction fuel generalizing size cursor with
  | zero => exact Nat.le_refl _
  | succ fuel ih =>
    unfold scheduleVarint
    split
    · change 4 ≤ 7 * (fuel + 1)
      omega
    · simp only [List.length_append]
      have tail := ih (size / 128) (cursor + 1)
      change 2 + (5 + _) ≤ _
      omega

theorem prefixSchedule_length (p : Placement) : (prefixSchedule p).length ≤ 40 := by
  unfold prefixSchedule
  simp only [List.length_append]
  have groups := scheduleVarint_length p 5 p.bytes.length p.outputPayload.base
  change 3 + _ + 2 ≤ _
  omega

theorem successExecution {start : Invocation} {raw : Encoder.Image} (entry : Entry raw start)
    (layout : RawLayout raw) (verified : Encoder.Verified raw) (allowed : ProducesOutput start.place) :
    ∃ after serialized trace, SuccessExecution start raw after serialized trace := by
  obtain ⟨head, setup, entryABI, position⟩ := initializeLoop entry allowed
  obtain ⟨tail, bytes, loopTrace, loop, limited⟩ := runChunkLoop entry layout verified allowed head 0 [] position
  have finished := loop.doneResult
  obtain ⟨after, actualTail, written⟩ :=
    finishSuccess entry allowed tail bytes finished (entryABI.trans loop.untouched)
  refine ⟨after, bytes, _, ⟨(setup.append loop.path).append actualTail, written, finished.reference,
    finished.budget, ?_, ⟨head, tail, loopTrace, loop, rfl⟩⟩⟩
  unfold instructionBound
  simp only [List.length_append, startTrace_length]
  have prefixLimit := prefixSchedule_length start.place
  have tailLength : (finishTrace start.place).length = 19 := by change 19 = 19; rfl
  rw [tailLength]
  have size : countChunks (start.place.bytes.length - 0) ≤ start.place.bytes.length / 65536 + 1 := by
    unfold countChunks
    omega
  have total := Nat.mul_le_mul_right (96 + Encoder.retirementBound 65536) size
  omega

theorem successfulReference {start : Invocation} {raw : Encoder.Image}
    {after : Cursor start} {bytes : List UInt8} {trace : List Event}
    (allowed : ProducesOutput start.place) (success : SuccessExecution start raw after bytes trace) :
    Reference start (start.withMachine after.machine) := by
  have maxCount : start.place.bytes.length ≤ maxUncompressedLength := by
    have count := allowed.1
    unfold maxUncompressedLength
    omega
  have grant := allowed.2.2
  have scratch := allowed.2.1
  have disposition : refused start.place = none := by
    unfold refused
    simp [Nat.not_lt.mpr maxCount, Nat.not_lt.mpr grant, Nat.not_lt.mpr scratch]
  have declared : start.place.bytes.toByteArray.size ≤ maxUncompressedLength := by
    simpa [List.size_toByteArray] using maxCount
  have decompresses := success.reference.whole declared
  have bound := success.size
  have fits : 24 + (outputBytes start.place bytes).length ≤ start.place.outputCapacity := by
    unfold requiredCapacity at grant
    unfold SnappyReference.blockBound at bound
    omega
  unfold Reference
  rw [disposition]
  exact ⟨outputBytes start.place bytes, (after.registers.gprs 10).trans (congrArg some success.result.status),
    (by simpa [outputBytes, prefixBytes, List.size_toByteArray, preambleMaxLength] using decompresses), success.size, fits, success.result.words.1, success.result.words.2, success.result.bytes⟩

theorem refusedReference {start : Invocation} {after : Cursor start}
    (refusal : ¬ProducesOutput start.place)
    (status : after.cpu.reg 10 = (if 2 ^ 32 ≤ start.place.bytes.length then 3 else 1))
    (untouched : UnchangedOutput start (start.withMachine after.machine)) :
    Reference start (start.withMachine after.machine) := by
  unfold Reference refused
  have k := after.registers.gprs 10
  have result : readGpr after.machine 10 = some (if 2 ^ 32 ≤ start.place.bytes.length then 3 else 1) :=
    k.trans (congrArg some status)
  by_cases large : 2 ^ 32 ≤ start.place.bytes.length
  · have threshold : maxUncompressedLength < start.place.bytes.length := by
      unfold maxUncompressedLength
      omega
    simpa [threshold, large, SnappyReference.Refusal.status, Invocation.withMachine] using And.intro result untouched
  · have threshold : ¬maxUncompressedLength < start.place.bytes.length := by
      unfold maxUncompressedLength
      omega
    have notEnough : start.place.scratchCapacity < 32776 ∨ start.place.outputCapacity < requiredCapacity start.place := by
      by_cases scratch : 32776 ≤ start.place.scratchCapacity
      · apply Or.inr
        exact Nat.lt_of_not_ge (fun output => refusal ⟨Nat.lt_of_not_ge large, scratch, output⟩)
      · exact .inl (Nat.lt_of_not_ge scratch)
    simpa [threshold, notEnough, large, SnappyReference.Refusal.status, Invocation.withMachine] using And.intro result untouched

end Snappy.Compress.RISCV64

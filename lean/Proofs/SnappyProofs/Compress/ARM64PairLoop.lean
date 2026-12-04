import SnappyProofs.Compress.ARM64Loop
import SnappyProofs.Compress.ARM64PublicCall

namespace Snappy.Compress.ARM64

open Arm64

theorem ChunkRound.agrees {left right : Invocation} (same : PublicEq left right)
    (a : Entry left) (b : Entry right) {consumed : Nat} {encoded nextLeft nextRight : List UInt8}
    {nl nr : Nat} {tl tr : List Access}
    (leftRound : ChunkRound left consumed (bodyBytes left encoded).length nextLeft nl tl)
    (rightRound : ChunkRound right consumed (bodyBytes right encoded).length nextRight nr tr) :
    nextLeft = nextRight ∧ nl = nr ∧ tl = tr := by
  obtain ⟨beforeLeft, returnedLeft, bytesLeft, retiredLeft, logLeft, grantLeft, resultLeft, rfl, rfl, rfl⟩ := leftRound
  obtain ⟨beforeRight, returnedRight, bytesRight, retiredRight, logRight, grantRight, resultRight, rfl, rfl, rfl⟩ := rightRound
  have agreeLen : min (right.place.input.size - consumed) 65536 = min (left.place.input.size - consumed) 65536 := by
    rw [same.place]
  have agreeUsed : (bodyBytes right encoded).length = (bodyBytes left encoded).length := by
    simp [bodyBytes, prefixBytes, same.place]
  rw [agreeLen, agreeUsed] at grantRight
  obtain ⟨rfl, rfl, bytesEq⟩ := grantLeft.public_result same a b grantRight resultLeft resultRight
  exact ⟨bytesEq, rfl, by rw [same.pc, same.frame]⟩

structure Accepted (start : Invocation) : Prop where
  input : start.place.input.size < 2 ^ 32
  scratch : 32776 ≤ start.place.scratchCapacity
  output : SnappyReference.byteListHeaderSize + SnappyReference.blockBound start.place.input.size ≤
    start.place.outputCapacity

theorem Accepted.for_peer {left right : Invocation} (same : PublicEq left right) (accepted : Accepted left) :
    Accepted right := by
  exact ⟨by rw [← same.place]; exact accepted.input, by rw [← same.place]; exact accepted.scratch,
    by rw [← same.place]; exact accepted.output⟩

set_option maxHeartbeats 4000000 in
theorem replay_pair_chunks {left right : Invocation} (same : PublicEq left right)
    (a : Entry left) (b : Entry right)
    (accept : Accepted left) {first second : State} {consumed : Nat} {encoded : List UInt8}
    (leftLoop : LoopState left first consumed encoded) (rightLoop : LoopState right second consumed encoded) :
    ∃ finishL finishR serialized count trace,
      ActualPath left.cpu.pc count trace first finishL ∧
      ActualPath right.cpu.pc count trace second finishR ∧
      LoopDone left finishL serialized ∧ LoopDone right finishR serialized := by
  have acceptRight := accept.for_peer same
  have nEq : right.place.input.size = left.place.input.size := by rw [same.place]
  generalize residue : left.place.input.size - consumed = remaining
  induction remaining using Nat.strongRecOn generalizing first second consumed encoded with
  | ind remaining ih =>
    by_cases more : consumed < left.place.input.size
    · have rightMore : consumed < right.place.input.size := by rwa [nEq]
      let length := min (left.place.input.size - consumed) 65536
      have positive : 0 < length := (chunkCount_bound more).1
      have fits : consumed + length ≤ left.place.input.size := (chunkCount_bound more).2.2
      obtain ⟨middleL, bytesL, stepL, logL, _, runL, _, nextL, roundL⟩ :=
        replay_one_chunk a leftLoop more accept.input accept.scratch accept.output
      obtain ⟨middleR, bytesR, stepR, logR, _, runR, _, nextR, roundR⟩ :=
        replay_one_chunk b rightLoop rightMore acceptRight.input acceptRight.scratch acceptRight.output
      obtain ⟨bytesEq, stepsEq, logsEq⟩ := roundL.agrees same a b roundR
      rw [nEq] at nextR
      rw [← bytesEq] at nextR
      rw [← stepsEq, ← logsEq] at runR
      obtain ⟨finishL, finishR, serialized, suffixCount, suffixTrace, endL, endR, resultL, resultR⟩ :=
        ih (left.place.input.size - (consumed + length)) (by omega) nextL nextR rfl
      exact ⟨finishL, finishR, serialized, _, _, runL.append endL, runR.append endR, resultL, resultR⟩
    · have sameCount : consumed = left.place.input.size := by have := leftLoop.within; omega
      subst consumed
      have finalRight : LoopState right second right.place.input.size encoded := nEq.symm ▸ rightLoop
      obtain ⟨finishL, logL, pathL, _, resultL, traceL⟩ := loop_finished a leftLoop
      obtain ⟨finishR, logR, pathR, _, resultR, traceR⟩ := loop_finished b finalRight
      have sameLog : logL = logR := traceL.trans ((congrArg (fun pc => fetches pc [156, 160]) same.pc).trans traceR.symm)
      rw [sameLog] at pathL
      exact ⟨finishL, finishR, encoded, 2, logR, pathL, pathR, resultL, resultR⟩

end Snappy.Compress.ARM64

import SnappyProofs.FrameUncompress.X86_64CompressedBlockTrace
import SnappyProofs.UncompressBlock.X86_64DecodeBody

namespace Snappy.FrameUncompress.X86_64

open X86
open Snappy.ReadLength.X86_64 (Access)
open Snappy.UncompressBlock.X86_64

namespace CompressedBlockTrace

open EthLib.Networking.Snappy

private theorem remainingTag {s : Cpu} {consumed : Nat} (remaining : consumed < sourceSize s) :
    (sourceBytes s).drop consumed =
      streamTag s consumed :: (sourceBytes s).drop (consumed + 1) := by
  have inside : consumed < (sourceBytes s).length := by rwa [source_length]
  rw [List.drop_eq_getElem_cons inside]
  simp [sourceBytes, streamTag, List.getElem_map, List.getElem_range]

private theorem atExhausted {s : Cpu} {consumed fuel : Nat} {produced output : ByteArray}
    (endOfInput : consumed = sourceSize s) (decoded : decodeSuffix s consumed produced fuel = some output) :
    output = produced := by
  have empty : (sourceBytes s).drop consumed = [] := List.drop_eq_nil_of_le (by simp [source_length, endOfInput])
  simpa [decodeSuffix, empty, decompressElements, Except.toOption] using decoded.symm

private theorem reachesInitializedOutput {start : CallState} (entry : CallEntry start) (fuel : Nat)
    {s : Cpu} {consumed : Nat} {produced output : ByteArray}
    (ready : LoopEntry start.cpu s consumed produced) (measure : sourceSize start.cpu - consumed ≤ fuel)
    (decoded : decodeSuffix start.cpu consumed produced fuel = some output) :
    ∃ final trace, Traced start.cpu.rip trace s final ∧ LoopEntry start.cpu final (sourceSize start.cpu) output := by
  induction fuel generalizing s consumed produced with
  | zero =>
    have before := ready.sourceWithin
    have all : consumed = sourceSize start.cpu := by omega
    have bytes := atExhausted all decoded
    exact ⟨s, [], .done _, all ▸ bytes.symm ▸ ready⟩
  | succ fuel ih =>
    by_cases all : consumed = sourceSize start.cpu
    · have bytes := atExhausted all decoded
      exact ⟨s, [], .done _, all ▸ bytes.symm ▸ ready⟩
    · have before := ready.sourceWithin
      have more : consumed < sourceSize start.cpu := by omega
      obtain ⟨next, prefixTrace, _, path, _, _, result⟩ := replay_one_element entry ready more
      unfold decodeSuffix at decoded
      rw [remainingTag more, Snappy.UncompressBlock.decompressElements_first] at decoded
      cases action : Snappy.UncompressBlock.relativeElement (outputSize start.cpu) (streamTag start.cpu consumed)
          ((sourceBytes start.cpu).drop (consumed + 1)) produced with
      | none => simp [action] at decoded
      | some pair =>
        obtain ⟨width, nextBytes⟩ := pair
        rw [action] at decoded result
        change LoopEntry start.cpu next (consumed + 1 + width) nextBytes at result
        have rest : decodeSuffix start.cpu (consumed + 1 + width) nextBytes fuel = some output := by
          unfold decodeSuffix
          simpa only [Option.bind_some, List.drop_drop, Nat.add_comm width (consumed + 1)] using decoded
        obtain ⟨final, suffixTrace, finished, complete⟩ := ih result (by omega) rest
        exact ⟨final, _, path.append finished, complete⟩

private theorem successfulBody {start : CallState} (entry : CallEntry start) {output : ByteArray}
    (good : reference start.cpu = .ok output) :
    ∃ body trace, Traced start.cpu.rip trace start.cpu body ∧ body.rip = start.cpu.rip + 376#64 ∧
      body.ms = none ∧ body.regs.rsp = start.cpu.regs.rsp ∧
      CellsUnchangedOutsideOutput start.cpu body ∧ InitializedOutput start.cpu body output.size := by
  have succeeds : decodeSuffix start.cpu 0 ByteArray.empty (sourceSize start.cpu) = some output ∧
      output.size = outputSize start.cpu := by
    unfold reference SnappyReference.uncompressBlock at good
    rw [source_length] at good
    unfold decodeSuffix
    rw [List.drop_zero]
    cases evaluate : decompressElements (outputSize start.cpu) (sourceBytes start.cpu) ByteArray.empty (sourceSize start.cpu) with
    | error why => simp [evaluate, bind, Except.bind, Except.mapError] at good
    | ok bytes =>
      by_cases exactSize : bytes.size = outputSize start.cpu
      · have value : bytes = output := by simpa [evaluate, bind, Except.bind, Except.mapError, exactSize, pure, Except.pure] using good
        subst output
        exact ⟨rfl, exactSize⟩
      · simp [evaluate, bind, Except.bind, Except.mapError, exactSize] at good
  obtain ⟨first, _, prelude, _, _⟩ := replay_prelude entry
  obtain ⟨done, _, body, tail⟩ := reachesInitializedOutput entry (sourceSize start.cpu)
    (prelude_initializes_loop entry) (by omega) succeeds.1
  have position := position_of_loop tail
  obtain ⟨ended, _, _, last, _, endedPC, endedRegs, endedMem, endedLive⟩ :=
    replay_end_of_input entry tail (position.image entry) rfl
  have relocated : Position start.cpu ended (sourceSize start.cpu) output := by
    apply position.relocate endedMem endedLive <;> rw [endedRegs]
  obtain ⟨final, _, _, compare, _, finalPC, finalRegs, finalMem, finalLive⟩ :=
    replay_check_output entry endedPC (relocated.image entry) endedLive
  have full : ended.regs.r11 = ended.regs.r10 := by
    rw [relocated.outputCursor, relocated.outputEnd, succeeds.2]
  have scope := (position.outside.relocate endedMem).relocate finalMem
  have initialized := (tail.initialized.relocate endedMem).relocate finalMem
  refine ⟨final, _, prelude.append (body.append (last.append compare)), ?_, finalLive, ?_, scope, initialized⟩
  · simpa [full] using finalPC
  · rw [finalRegs, endedRegs]
    exact tail.stack

private theorem mappedWrites {trace : List (List Snappy.UncompressBlock.X86_64.Access)} {a : Val}
    (written : a ∈ allWrites trace) : Written (trace.map (List.map blockAccess)) a := by
  obtain ⟨event, member, inEvent⟩ := List.mem_flatMap.mp written
  obtain ⟨store, occurs, cell⟩ := List.mem_flatMap.mp inEvent
  unfold Snappy.UncompressBlock.X86_64.Access.writeAddresses at cell
  split at cell
  · rename_i writes
    obtain ⟨i, within, equal⟩ := List.mem_map.mp cell
    exact ⟨_, List.mem_map.mpr ⟨_, member, rfl⟩, blockAccess store,
      List.mem_map.mpr ⟨_, occurs, rfl⟩, by simp [blockAccess, writes], ⟨i, List.mem_range.mp within, equal.symm⟩⟩
  · simp at cell

/-- Each successful output byte was written by an observed retirement of the
completed raw decoder call, irrespective of its previous value. -/
theorem successfulWrites {initial : CallState} (entry : CallEntry initial)
    {final : Cpu} {trace : List (List Snappy.UncompressBlock.X86_64.Access)}
    (completed : Completed initial final trace) {output : ByteArray}
    (good : reference initial.cpu = .ok output) (i : Nat) (inside : i < output.size) :
    Written (trace.map (List.map blockAccess)) (outputBase initial.cpu + BitVec.ofNat 64 i) := by
  obtain ⟨body, bodyTrace, ran, successPC, live, stack, cells, initialized⟩ := successfulBody entry good
  have link : body.mem.readSize .q initial.cpu.regs.rsp = callerLink initial.cpu := by
    apply readSize_eq_of_outside cells
    intro lane within writes
    exact entry.outputSeparate _ writes (.inr (.inr (.inr (.inr ⟨lane, within, rfl⟩))))
  have image := image_kept entry.code cells
    (fun address written requested => entry.outputSeparate address written (.inl requested))
  obtain ⟨after, suffix, _, ret, _, _, returnPC, _, _, _, _, _, _⟩ :=
    replay_ok entry successPC image live stack link
  have sameTrace := (complete_unique entry (ran.append ret) returnPC completed.1 completed.2).2
  have allWritten := writesSince_superset (CellsUnchangedOutsideOutput.of_memory (initial := initial.cpu) rfl) ran
    _ (initialized i inside)
  have inBody : outputBase initial.cpu + BitVec.ofNat 64 i ∈ allWrites bodyTrace := by
    simpa [writesSince] using allWritten
  rw [← sameTrace, List.map_append]
  exact (mappedWrites inBody).before

end CompressedBlockTrace
end Snappy.FrameUncompress.X86_64

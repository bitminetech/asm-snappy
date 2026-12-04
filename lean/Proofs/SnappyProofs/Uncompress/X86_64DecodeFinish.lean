import EthLib.Base.Proofs.ByteList
import SnappyProofs.Uncompress.X86_64ReturnPath
import SnappyProofs.Uncompress.X86_64PublishMemory
import SnappyProofs.Uncompress.X86_64PublishReplay

namespace Snappy.Uncompress.X86_64

open X86
open Snappy.ReadLength.X86_64 (Access CallState)
open Snappy.UncompressBlock.X86_64 (Corresponds ByteView)
open Snappy.GetUncompressedLength.X86_64 (sameMachineFrame)

private theorem block_error {source : List UInt8} {n : Nat} {failure : SnappyReference.Refusal}
    (result : SnappyReference.uncompressBlock source n = .error failure) : failure = .corrupt := by
  unfold SnappyReference.uncompressBlock at result
  cases answer : EthLib.Networking.Snappy.decompressElements n source ByteArray.empty source.length with
  | error reason =>
    simp only [answer, Except.mapError, bind, Except.bind] at result
    exact (Except.error.inj result).symm
  | ok bytes =>
    simp only [answer, Except.mapError, bind, Except.bind] at result
    split at result
    · cases result
    · exact (Except.error.inj result).symm

theorem wrapper_reference {s : Invocation} {n used : Nat}
    (parsed : SnappyReference.readLength s.place.bytes = some (n, used)) :
    specification s =
      if s.place.capacity < 24 + n then .error .bufferTooSmall
      else SnappyReference.uncompressBlock (s.place.bytes.drop used) n := by
  unfold specification
  rw [← Snappy.Uncompress.through_callees_matches_reference]
  have bytes : (⟨s.place.bytes.toArray⟩ : ByteArray).toList = s.place.bytes := by
    simp [EthLib.Base.toList_eq_data_toList]
  unfold Snappy.Uncompress.throughCallees
  rw [bytes, parsed]
  rfl

theorem wrapper_corrupt {s : Invocation} (parsed : SnappyReference.readLength s.place.bytes = none) :
    specification s = .error .corrupt := by
  unfold specification
  rw [← Snappy.Uncompress.through_callees_matches_reference]
  have bytes : (⟨s.place.bytes.toArray⟩ : ByteArray).toList = s.place.bytes := by
    simp [EthLib.Base.toList_eq_data_toList]
  unfold Snappy.Uncompress.throughCallees
  rw [bytes, parsed]

structure DecodeDone (s : Invocation) (decoder : Cpu) (finish : Cpu) (trace : List (List Access)) : Prop where
  replay : Path s.place.code trace decoder finish
  running : finish.ms = none
  abi : ABI s {s with cpu := finish}
  effects : Effects s {s with cpu := finish}
  reference : ReferenceAt s finish
  shape : trace = decoderCheckTrace decoder ++
    (if decoder.regs.rax = 0#64 then publishTrace s.place.code (s.place.slot 8) s.place.output else []) ++
    restoreTrace s.place.code (s.place.slot 8)
  preserves : ∀ address, ¬ s.place.outputRegion.contains address 1 → finish.mem.read address = decoder.mem.read address

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3800000 in
theorem finish_decoder {s : Invocation} {reader : CallState} {before : Cpu} {n used count : Nat}
    {final : Snappy.UncompressBlock.X86_64.CallState} {trace}
    (entry : Entry s) (ready : GuardReady s reader before n used)
    (layout : DecoderLayout s before n used)
    (parsed : SnappyReference.readLength s.place.bytes = some (n, used))
    (readerReference : Snappy.ReadLength.X86_64.callReference (readerStart s) reader)
    (machine : sameMachineFrame s.cpu (decoderPreparation before))
    (decoded : DecodeTransition (decoderState s (decoderPreparation before)) final count trace) :
    ∃ finish events, DecodeDone s final.cpu finish events := by
  let choice := decoderDecision final.cpu
  obtain ⟨pop, finPC, live, _⟩ := decoded.abi
  have pc : final.cpu.rip = s.place.code + 106#64 := finPC.trans layout.link
  have sp : final.cpu.regs.rsp = s.place.slot 8 := by
    rw [show final.cpu.regs.rsp = (decoderPreparation before).regs.rsp + 8 from pop, layout.stack]
    rfl
  have image := decoder_keeps_wrapper_image entry ready layout readerReference decoded
  have target : canonical (final.cpu.rip + 31#64) = true := by
    rw [pc]
    simpa [BitVec.add_assoc] using entry.layout.wrapperValid.2 137 (by change 137 < 143; decide)
  obtain ⟨dispatch, active, decisionPc, regs, memory, controlFrame⟩ := replay_decoder_check live pc image target
  have dispatchFrame := (machine.trans (decoder_machine_frame decoded).2).trans controlFrame
  have dispatchStack : choice.regs.rsp = s.place.slot 8 := (congrArg Regs.rsp regs).trans sp
  have decodedDestination := (decoder_machine_frame decoded).1.trans layout.destination
  have destination : choice.regs.rbx = s.place.output := (congrArg Regs.rbx regs).trans decodedDestination
  have dispatchImage : ImageLoaded s.place.code choice.mem := memory.symm ▸ image
  obtain ⟨preparedSaved, preparedReturn⟩ := decoder_saves_frame_words entry ready layout readerReference
  have saved : choice.mem.readSize .q (s.place.slot 40) = s.cpu.regs.rbx := by
    rw [show choice.mem = _ from memory]
    exact (decoded_stack_word entry ready layout decoded (offset := 40) (by decide)).trans preparedSaved
  have caller : choice.mem.readSize .q (s.place.slot 48) = returnAddress s := by
    rw [show choice.mem = _ from memory]
    exact (decoded_stack_word entry ready layout decoded (offset := 48) (by decide)).trans preparedReturn
  have oldCapacity := decoder_keeps_capacity entry ready layout readerReference decoded
  have reference : Corresponds (decoderPreparation before) final.cpu
      (SnappyReference.uncompressBlock (s.place.bytes.drop used) n) := by
    have result := decoded.reference
    change Corresponds (decoderPreparation before) final.cpu
      (Snappy.UncompressBlock.X86_64.reference (decoderPreparation before)) at result
    rwa [reference_for_decoder entry ready layout readerReference] at result
  have outer := (wrapper_reference parsed).trans (ite_eq_right (Nat.not_lt.mpr ready.capacity))
  cases answer : SnappyReference.uncompressBlock (s.place.bytes.drop used) n with
  | error failure =>
    rw [answer] at reference
    have status : final.cpu.regs.rax = 2#64 := reference
    have nonzero : final.cpu.regs.rax ≠ 0#64 := by rw [status]; decide
    have restorePC : choice.rip = s.place.code + 137#64 := by
      rw [show choice.rip = _ from decisionPc, ite_eq_right nonzero]
    have done := restore_to_caller entry ⟨active, restorePC, dispatchStack, dispatchImage, saved, caller, dispatchFrame⟩
    have ref : ReferenceAt s (restored choice) := by
      unfold ReferenceAt
      rw [done.memory, show choice.mem = _ from memory, outer, answer, block_error answer]
      exact ⟨oldCapacity, done.status.trans ((congrArg Regs.rax regs).trans status)⟩
    refine ⟨_, _, ⟨dispatch.append done.replay, done.running, done.abi, done.effects, ref, ?_, ?_⟩⟩
    · simp [nonzero]
    · intro address _
      rw [done.memory, show choice.mem = _ from memory]
  | ok bytes =>
    rw [answer] at reference
    change final.cpu.regs.rax = 0#64 ∧ ByteView final.cpu.mem
      (Snappy.UncompressBlock.X86_64.outputBase (decoderPreparation before)) bytes at reference
    obtain ⟨status, payload⟩ := reference
    have publishPC : choice.rip = s.place.code + 111#64 := by
      rw [show choice.rip = _ from decisionPc, ite_eq_left status]
    have cap : 24 ≤ s.place.capacity := by have enough := ready.capacity; omega
    have ⟨publish, postImage, postFrame⟩ := replay_publication entry active publishPC destination cap dispatchImage
    have target : canonical (choice.rip + 26#64) = true := by
      rw [publishPC]
      simpa [BitVec.add_assoc] using entry.layout.wrapperValid.2 137 (by change 137 < 143; decide)
    have ⟨postLive, postPC, postStatus, _, postStack, postMemory⟩ := publication_effect choice active target
    let out := published choice
    have nBound : n < 2 ^ 64 := by
      have n32 := (Snappy.ReadLength.reference_result_invariants parsed).1
      omega
    have preparedLength : (decoderPreparation before).mem.readSize .q (s.place.slot 32) = BitVec.ofNat 64 n := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt nBound]
      have size := layout.outputSize
      unfold Snappy.UncompressBlock.X86_64.outputSize at size
      rw [layout.outputDescriptor] at size
      change ((decoderPreparation before).mem.readSize .q (s.place.slot 24 + 8#64)).toNat = n at size
      rwa [slot_add s.place 24 8] at size
    have size : choice.mem.readSize .q (choice.regs.rsp + 24#64) = BitVec.ofNat 64 n := by
      rw [dispatchStack, slot_add s.place 8 24, show choice.mem = _ from memory]
      exact (decoded_stack_word entry ready layout decoded (offset := 32) (by decide)).trans preparedLength
    have publishedMemory : out.mem = publicationMemory s final.cpu.mem (BitVec.ofNat 64 n) := by
      rw [show out.mem = _ from postMemory, destination, size, show choice.mem = _ from memory]
      rfl
    have postSaved : out.mem.readSize .q (s.place.slot 40) = s.cpu.regs.rbx := by
      rw [publishedMemory, published_keeps_stack_word entry cap (offset := 40) (by decide), ← (show choice.mem = _ from memory)]
      exact saved
    have postReturn : out.mem.readSize .q (s.place.slot 48) = returnAddress s := by
      rw [publishedMemory, published_keeps_stack_word entry cap (offset := 48) (by decide), ← (show choice.mem = _ from memory)]
      exact caller
    have restorePc : out.rip = s.place.code + 137#64 := by
      rw [show out.rip = _ from postPC, publishPC, BitVec.add_assoc]
      rfl
    have done := restore_to_caller entry ⟨postLive, restorePc, postStack.trans dispatchStack,
      postImage, postSaved, postReturn, dispatchFrame.trans postFrame⟩
    have complete := dispatch.append (publish.append done.replay)
    have outSize := Snappy.Uncompress.block_result_length answer
    have ref : ReferenceAt s (restored out) := by
      unfold ReferenceAt
      rw [done.memory, publishedMemory, outer, answer]
      dsimp only
      rw [outSize]
      obtain ⟨capacityWord, offsetWord, sizeWord⟩ := published_words entry cap final.cpu.mem (BitVec.ofNat 64 n)
      have finalPayload : ByteView final.cpu.mem (s.place.output + 24#64) bytes := by
        rw [layout.outputBase] at payload
        exact payload
      exact ⟨capacityWord.trans oldCapacity, done.status.trans postStatus, offsetWord, sizeWord,
        published_payload entry (outSize.symm ▸ ready.capacity) finalPayload _⟩
    refine ⟨_, _, ⟨complete, done.running, done.abi, done.effects, ref, ?_, ?_⟩⟩
    · change (decoderDecision final.cpu).regs.rsp = s.place.slot 8 at dispatchStack
      simp [status, dispatchStack, List.append_assoc]
    · intro address outside
      rw [done.memory, publishedMemory, published_keeps_other_byte entry cap outside]

end Snappy.Uncompress.X86_64

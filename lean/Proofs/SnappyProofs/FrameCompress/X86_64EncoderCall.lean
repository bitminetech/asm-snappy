import SnappyProofs.FrameCompress.X86_64EncoderLayout
import SnappyProofs.FrameCompress.X86_64LinkedPath
import SnappyProofs.CompressBlock.X86_64Call
import SnappyProofs.CompressBlock.X86_64DataTrace

namespace Snappy.FrameCompress.X86_64

open X86
open Snappy.CompressBlock.X86_64 (Extent ContainsByte callInput callRetirementBound
  outputBase callerTarget PreservesCaller OutsideCallWrites CallReadByte CallWriteByte
  spanBytes inputView inputView_list spanBytes_at spanBytes_slice InitialKnown ScopedInvocation ReadHistory)

def chunkBytes (s : Invocation) (start size : Nat) : ByteArray :=
  ((s.place.input.toList.drop start).take size).toByteArray

theorem chunk_size {s : Invocation} {start length : Nat} (inside : start + length ≤ s.place.input.size) :
    (chunkBytes s start length).size = length := by
  have size : s.place.input.toList.length = s.place.input.size := by
    rw [EthLib.Base.toList_eq_data_toList, Array.length_toList, ByteArray.size_data]
  simp only [chunkBytes, List.size_toByteArray, List.length_take, List.length_drop, size]
  omega

theorem span_of_input {s : Invocation} {current : Mem}
    (input : ∀ i b, s.place.input.toList[i]? = some b →
      current.read (s.place.source + BitVec.ofNat 64 i) = b.toBitVec) :
    spanBytes current s.place.source s.place.input.size = s.place.input.toList := by
  have length : s.place.input.toList.length = s.place.input.size := by
    rw [EthLib.Base.toList_eq_data_toList, Array.length_toList, ByteArray.size_data]
  apply List.ext_getElem
  · simp [spanBytes, length]
  · intro i left right
    rw [spanBytes_at left, input i s.place.input.toList[i] (List.getElem?_eq_getElem right)]

theorem EncoderLayout.inputBytes {s : Invocation} {ready : Cpu} {position length preamble : Nat}
    (a : EncoderLayout s ready position length preamble)
    (input : ∀ i b, s.place.input.toList[i]? = some b →
      ready.mem.read (s.place.source + BitVec.ofNat 64 i) = b.toBitVec) :
    callInput ready = chunkBytes s position length := by
  unfold callInput
  rw [a.count, a.source]
  unfold inputView chunkBytes
  rw [spanBytes_slice a.inputBound, span_of_input input]

structure EncodedBlock (s : Invocation) (ready finish : Cpu) (position length preamble : Nat)
    (data : ByteArray) (trace : List Observation) : Prop where
  live : finish.ms = none
  pc : finish.rip = s.place.code + 237#64
  stack : finish.regs.rsp = s.place.localBase
  status : finish.regs.rax = 0
  restores : PreservesCaller ready finish
  encoding : SnappyReference.blockElementsEncoding (chunkBytes s position length) data
  output : spanBytes finish.mem (s.place.scratch + BitVec.ofNat 64 (32776 + preamble))
    data.size = data.toList
  cursor : finish.mem.readSize .q (s.place.localBase + 24#64) =
    s.place.scratch + BitVec.ofNat 64 (32776 + preamble) + BitVec.ofNat 64 data.size
  unchanged : ∀ loc, OutsideCallWrites ready data.size loc → finish.mem.read loc = ready.mem.read loc
  cost : trace.length ≤ callRetirementBound length
  measured : ∃ accesses learned,
    Snappy.CompressBlock.X86_64.DataTrace (CallReadByte ready) (CallWriteByte ready) accesses ∧
    ReadHistory (InitialKnown ready) accesses ∧
    ScopedInvocation (blockBase s.place.code) (InitialKnown ready) ready finish trace.length accesses learned ∧
    (∀ loc, ContainsByte (outputBase ready) data.size loc → learned loc) ∧
    (∀ loc, (Snappy.CompressBlock.X86_64.cursorExtent ready).contains loc → learned loc) ∧
    trace.flatMap Observation.accesses = encoderAccesses accesses

theorem EncoderLayout.invoke {s : Invocation} {ready : Cpu} {position length preamble : Nat}
    (entry : Entry s) (a : EncoderLayout s ready position length preamble)
    (input : ∀ i b, s.place.input.toList[i]? = some b →
      ready.mem.read (s.place.source + BitVec.ofNat 64 i) = b.toBitVec) :
    ∃ finish data trace, LinkedPath s.place.code ready finish trace ∧
      EncodedBlock s ready finish position length preamble data trace := by
  obtain ⟨finish, data, count, accesses, run, bound, live, status, restores, encoded, stored,
    cursor, unchanged, allowed, history, learned, scopeProof, dataKnown, cursorKnown⟩ :=
      Snappy.CompressBlock.X86_64.compress_block_call (a.callEntry entry)
  obtain ⟨trace, execution, cost, view⟩ := encoder_linked run
  rw [a.inputBytes input] at encoded
  rw [a.output] at stored
  rw [a.output, a.cursor] at cursor
  rw [a.count, ← cost] at bound
  rw [← cost] at scopeProof
  have stack : finish.regs.rsp = s.place.localBase := by
    rw [restores.stack, a.stack, Placement.localBase]
    bv_omega
  exact ⟨finish, data, trace, execution,
    ⟨live, restores.returned.trans a.link, stack, status, restores, encoded, stored, cursor, unchanged,
      bound, accesses, learned, allowed, history, scopeProof, dataKnown, cursorKnown, view⟩⟩

end Snappy.FrameCompress.X86_64

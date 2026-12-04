import SnappyProofs.Compress.X86_64EncoderLayout
import SnappyProofs.Compress.X86_64Path
import SnappyProofs.CompressBlock.X86_64Call
import SnappyProofs.CompressBlock.X86_64Expected

namespace Snappy.Compress.X86_64

open X86
open Snappy.CompressBlock.X86_64 (Extent ContainsByte callInput callRetirementBound
  outputBase callerTarget PreservesCaller OutsideCallWrites CallReadByte TightCallWriteByte Access DataTrace sourceBase sourceLength cursorExtent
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

theorem EncoderLayout.inputBytes {s : Invocation} {ready : Cpu} {position length written : Nat}
    (a : EncoderLayout s ready position length written)
    (input : ∀ i b, s.place.input.toList[i]? = some b →
      ready.mem.read (s.place.source + BitVec.ofNat 64 i) = b.toBitVec) :
    callInput ready = chunkBytes s position length := by
  unfold callInput
  rw [a.count, a.source]
  unfold inputView chunkBytes
  rw [spanBytes_slice a.inputBound, span_of_input input]

def EncoderLayout.callState {s : Invocation} {ready : Cpu} {position length written : Nat}
    (_ : EncoderLayout s ready position length written) : Snappy.CompressBlock.X86_64.CallState :=
  ⟨blockBase s.place.code, s.ram, ready, s.place.target + BitVec.ofNat 64 (24 + written),
    s.place.localBase, length⟩

theorem EncoderLayout.owned {s : Invocation} {ready : Cpu} {position length written : Nat}
    (a : EncoderLayout s ready position length written) (entry : Entry s) :
    Snappy.CompressBlock.X86_64.TightOwnedEntry a.callState :=
  ⟨a.callEntry entry, a.output.symm, a.cursor.symm, a.count.symm⟩

structure EncodedBlock (s : Invocation) (ready finish : Cpu) (position length written : Nat)
    (data : ByteArray) (steps : Nat) (trace : List Access) : Prop where
  live : finish.ms = none
  pc : finish.rip = s.place.code + 207#64
  stack : finish.regs.rsp = s.place.localBase
  status : finish.regs.rax = 0
  restores : PreservesCaller ready finish
  encoding : SnappyReference.blockElementsEncoding (chunkBytes s position length) data
  output : spanBytes finish.mem (s.place.target + BitVec.ofNat 64 (24 + written)) data.size = data.toList
  cursor : finish.mem.readSize .q s.place.localBase =
    s.place.target + BitVec.ofNat 64 (24 + written) + BitVec.ofNat 64 data.size
  unchanged : ∀ loc, OutsideCallWrites ready data.size loc → finish.mem.read loc = ready.mem.read loc
  cost : steps ≤ callRetirementBound length
  tight : data.size ≤ length + length / 15 + 1
  localCall : Block.Invocation (blockBase s.place.code) ready finish steps trace
  granted : DataTrace (CallReadByte ready) (TightCallWriteByte ready) trace
  reads : ReadHistory (InitialKnown ready) trace

theorem EncoderLayout.invoke {s : Invocation} {ready : Cpu} {position length written : Nat}
    (entry : Entry s) (a : EncoderLayout s ready position length written)
    (input : ∀ i b, s.place.input.toList[i]? = some b →
      ready.mem.read (s.place.source + BitVec.ofNat 64 i) = b.toBitVec) :
    ∃ finish data steps trace, Path s.place.code ready finish steps trace ∧
      EncodedBlock s ready finish position length written data steps trace := by
  obtain ⟨finish, data, count, accesses, run, bound, live, status, restores, encoded, stored,
    cursor, unchanged, allowed, history, tight, _⟩ :=
      Snappy.CompressBlock.X86_64.compress_block_call_tight (a.callEntry entry)
  rw [a.inputBytes input] at encoded
  rw [a.output] at stored
  rw [a.output, a.cursor] at cursor
  rw [a.count] at bound tight
  have stack : finish.regs.rsp = s.place.localBase := by
    rw [restores.stack, a.stack, Placement.localBase]
    bv_omega
  exact ⟨finish, data, count, accesses, encoder_path run,
    ⟨live, restores.returned.trans a.link, stack, status, restores, encoded, stored, cursor, unchanged,
      bound, tight, run, allowed, history⟩⟩

end Snappy.Compress.X86_64

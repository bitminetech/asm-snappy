import SnappyProofs.CompressBlock.ARM64CallSpec
import SnappyProofs.CompressBlock.ARM64EmptyTrace
import SnappyProofs.CompressBlock.ARM64LargeCall
import SnappyProofs.CompressBlock.ARM64LiteralGrant
import SnappyProofs.CompressBlock.ARM64SmallEncoding

namespace Snappy.CompressBlock.ARM64

open Arm64
open SnappyProofs.ARM64Memory

private theorem CallEntry.large {base : Addr} {s : State}
    (entry : TightCallEntry base s) (long : 17 ≤ callCount s) : LargeCall base s :=
  ⟨⟨entry.image, entry.running, entry.pc, entry.descriptor, entry.length, entry.cursorRead,
    long, entry.count, entry.scratchNoWrap, entry.work, entry.output, entry.sourceOutput, entry.tableOutput⟩,
    entry.cursorWrite, entry.cursorCode, entry.cursorOutput, entry.returnOutside⟩

structure CallResult (base : Addr) (s final : State) (bytes : ByteArray) (count : Nat) (trace : List Access) : Prop where
  runs : Invocation base s final count trace
  success : final.readReg64 .x0 = 0
  running : final.status = .Running
  output : spanBytes final.mem (callOutput s) bytes.size = bytes.toList
  cursor : final.mem.read64 (s.readReg64 .x2) = callOutput s + BitVec.ofNat 64 bytes.size
  reference : SnappyReference.blockElementsEncoding (callInput s) bytes
  effects : ∀ loc, Away (callOutput s) bytes.size loc → Away (s.readReg64 .x1) 32768 loc →
    Away (s.readReg64 .x2) 8 loc → final.mem.cells loc = s.mem.cells loc
  bound : count ≤ retirementBound (callCount s)
  outputRegister : final.readReg64 .x5 = callOutput s + BitVec.ofNat 64 bytes.size
  tight : bytes.size ≤ callCount s + callCount s / 15 + 1

private theorem CallEntry.empty {base : Addr} {s : State}
    (entry : TightCallEntry base s) (size : callCount s = 0) :
    ∃ final trace, CallResult base s final ByteArray.empty 8 trace := by
  have noBytes : s.mem.read64 (s.readReg64 .x0 + 8#64) = 0 := by
    apply BitVec.eq_of_toNat_eq
    exact size
  obtain ⟨final, trace, run, hMem, success, _, live, _, outReg⟩ :=
    empty_invocation entry.image entry.running entry.pc entry.descriptor entry.length entry.cursorRead
      entry.cursorWrite entry.cursorCode noBytes
  have inputEmpty : callInput s = ByteArray.empty := by
    unfold callInput
    rw [size]
    exact ByteArray.ext (by simp [spanBytes])
  refine ⟨final, trace, ⟨run, success, live, ?_, ?_, ?_, ?_, ?_, ?_, by simp⟩⟩
  · simp [spanBytes, EthLib.Base.toList_eq_data_toList]
  · rw [hMem, emptyMemory, write64_read64_same]
    exact (BitVec.add_zero (callOutput s)).symm
  · rw [inputEmpty]
    have e := (CertifiedPrefix.start ByteArray.empty).finish (by simp)
    simpa [EthLib.Networking.Snappy.emitLiteral] using e
  · intro loc _ _ away
    rw [hMem, emptyMemory, write64_cells_outside _ _ _ _ away]
  · rw [size]
    decide
  · simpa [callOutput] using outReg

private theorem CallEntry.small {base : Addr} {s : State}
    (entry : TightCallEntry base s) (positive : 0 < callCount s) (short : callCount s < 17) :
    ∃ final bytes count trace, CallResult base s final bytes count trace := by
  let length := s.mem.read64 (s.readReg64 .x0 + 8#64)
  let input := callSource s
  let output := callOutput s
  have size : length.toNat = callCount s := rfl
  have allowed := entry.output
  have capacity : outputBudget 3 (callCount s) = 3 + callCount s + callCount s / 6 := rfl
  obtain ⟨tag, _, literal⟩ := literal_grants length (by rwa [size]) (by rw [size]; exact entry.count)
    entry.image allowed (by rw [size, capacity]; omega)
    (by rw [size]; exact entry.work.source) (by rw [size]; exact entry.sourceOutput)
  have smaller : (length - 1).toNat < 60 := by
    rw [BitVec.toNat_sub_of_le (by change 1 ≤ length.toNat; omega), size]
    change callCount s - 1 < 60
    omega
  have payload : LiteralLayout base (s.mem.write8 output (tagByte (length - 1))) input
      (output + 1) length.toNat := by
    simpa only [literalHeaderMemory, literalHeaderSize, smaller, ite_true] using literal
  have sourceTag : ∀ i < length.toNat, input + BitVec.ofNat 64 i ≠ output := by
    intro i hi
    exact fun same => entry.sourceOutput i hi 0 (by rw [capacity]; omega)
      (same.trans (BitVec.add_zero output).symm)
  have slotApart : ∀ k < 8, ∀ i ≤ length.toNat,
      output + BitVec.ofNat 64 i ≠ s.readReg64 .x2 + BitVec.ofNat 64 k := by
    intro k hk i hi
    rw [size] at hi
    exact entry.cursorOutput k hk i (by rw [capacity]; omega)
  obtain ⟨final, _, success, encoded, cursor, _, _, live, traced, memory, outReg⟩ :=
    positive_small_encoding entry.image entry.running entry.pc entry.descriptor entry.length entry.cursorRead
      length input output rfl rfl rfl (by rwa [size]) (by rwa [size]) tag.tag tag.codeTag payload sourceTag
      entry.cursorWrite entry.cursorCode slotApart
  obtain ⟨count, trace, invocation, limited⟩ := traced entry.returnOutside
  let bytes := (spanBytes final.mem output (length.toNat + 1)).toByteArray
  have used : bytes.size = length.toNat + 1 := by simp [bytes, spanBytes]
  have inputList : callInput s = (spanBytes s.mem input length.toNat).toByteArray := rfl
  have advance : BitVec.ofNat 64 (length.toNat + 1) = 1#64 + length := by
    rw [Nat.add_comm, ← BitVec.ofNat_add_ofNat, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have resolvedCursor : output + 1 + length = callOutput s + BitVec.ofNat 64 bytes.size := by
    rw [used, BitVec.add_assoc, advance]
    rfl
  refine ⟨final, bytes, count, trace, ⟨invocation, success, live, ?_, cursor.trans resolvedCursor,
    ?_, ?_, ?_, outReg.trans resolvedCursor, ?_⟩⟩
  · rw [used]
    simp [bytes, output, EthLib.Base.toList_eq_data_toList]
  · rwa [inputList]
  · intro loc noOut _ noCursor
    rw [memory, write64_cells_outside _ _ _ _ noCursor]
    have untouched : ∀ i < length.toNat, loc ≠ output + 1 + BitVec.ofNat 64 i := by
      intro i hi
      change loc ≠ output + BitVec.ofNat 64 1 + BitVec.ofNat 64 i
      rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat]
      exact noOut (1 + i) (by rw [used]; omega)
    rw [literal_payload_outside _ _ _ _ _ untouched]
    have noTag := noOut 0 (by rw [used]; omega)
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at noTag
    simp [Memory.write8, output, noTag]
  · rw [size] at limited
    unfold retirementBound
    omega
  · rw [used, size]
    omega

/-- The exact ARM64 compressor returns a valid EthLib block encoding
for every admitted source length from zero through 65536 bytes. -/
theorem compress_call_tight {base : Addr} {s : State} (entry : TightCallEntry base s) :
    ∃ final bytes count trace, CallResult base s final bytes count trace := by
  by_cases empty : callCount s = 0
  · obtain ⟨final, trace, result⟩ := entry.empty empty
    exact ⟨final, ByteArray.empty, 8, trace, result⟩
  · by_cases small : callCount s < 17
    · exact entry.small (by omega) small
    · obtain ⟨final, bytes, count, trace, run, status, live, data, cursor, reference, effects, limited, outReg, tight⟩ :=
        large_call (entry.large (by omega))
      exact ⟨final, bytes, count, trace, ⟨run, status, live, data, cursor, reference, effects, limited, outReg, tight⟩⟩

theorem compress_call {base : Addr} {s : State} (entry : CallEntry base s) :
    ∃ final bytes count trace, CallResult base s final bytes count trace :=
  compress_call_tight entry.tight

/-- Any returned execution from the admitted call has the same
cursor and bytes as the verified EthLib encoding. -/
theorem compress_refinement {base : Addr} {s final : State} {count : Nat} {trace : List Access}
    (entry : CallEntry base s) (run : Invocation base s final count trace) :
    ∃ bytes, CallResult base s final bytes count trace := by
  obtain ⟨checked, bytes, retired, observed, correct⟩ := compress_call entry
  obtain ⟨rfl, rfl, rfl⟩ := Invocation.deterministic run correct.runs
  exact ⟨bytes, correct⟩

end Snappy.CompressBlock.ARM64

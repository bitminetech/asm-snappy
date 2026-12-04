import SnappyProofs.CompressBlock.ARM64LayoutSpec
import SnappyProofs.CompressBlock.ARM64SmallOutput
import SnappyProofs.CompressBlock.EthLib

namespace Snappy.CompressBlock.ARM64

open Arm64
open EthLib.Networking.Snappy EthLib.Networking.Proofs.Snappy.Encode

private theorem spanBytes_length (m : Memory) (a : Addr) (n : Nat) :
    (spanBytes m a n).length = n := by
  simp [spanBytes]

private theorem spanBytes_cons (m : Memory) (a : Addr) (n : Nat) :
    spanBytes m a (n + 1) = UInt8.ofBitVec (m.read8 a) :: spanBytes m (a + 1) n := by
  unfold spanBytes
  rw [List.ofFn_succ]
  congr 1
  · change UInt8.ofBitVec (m.read8 (a + 0#64)) = _
    rw [BitVec.add_zero]
  · apply congrArg List.ofFn
    funext i
    have addr : a + BitVec.ofNat 64 (i.val + 1) = a + BitVec.ofNat 64 1 + BitVec.ofNat 64 i.val := by
      rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat, Nat.add_comm 1 i.val]
    exact congrArg (fun ptr => UInt8.ofBitVec (m.read8 ptr)) addr

/-- The actual linked short path's output, viewed as a byte array, meets
the pinned EthLib decoder and the public output bound. -/
theorem positive_small_encoding {base : Addr} {s : State}
    (loaded : HasImage base s.mem) (running : s.status = .Running) (pc : s.pc = base)
    (descriptorRead : s.mem.canRead (s.readReg64 .x0) 8 = true)
    (lengthRead : s.mem.canRead (s.readReg64 .x0 + 8#64) 8 = true)
    (cursorRead : s.mem.canRead (s.readReg64 .x2) 8 = true)
    (count input output : Addr)
    (countValue : s.mem.read64 (s.readReg64 .x0 + 8#64) = count)
    (inputValue : s.mem.read64 (s.readReg64 .x0) = input)
    (outputValue : s.mem.read64 (s.readReg64 .x2) = output)
    (positive : 0 < count.toNat) (small : count.toNat < 17)
    (tagWrite : s.mem.canWrite output 1 = true)
    (tagOutsideCode : OutsideCode base output)
    (layout : LiteralLayout base (s.mem.write8 output (tagByte (count - 1))) input (output + 1) count.toNat)
    (tagApart : ∀ i < count.toNat, input + BitVec.ofNat 64 i ≠ output)
    (cursorWrite : s.mem.canWrite (s.readReg64 .x2) 8 = true)
    (cursorOutsideCode : ∀ k < 8, OutsideCode base (s.readReg64 .x2 + BitVec.ofNat 64 k))
    (cursorApart : ∀ k < 8, ∀ i ≤ count.toNat,
      output + BitVec.ofNat 64 i ≠ s.readReg64 .x2 + BitVec.ofNat 64 k) :
    ∃ final, FetchedSteps base s final ∧ final.readReg64 .x0 = 0 ∧
      SnappyReference.blockElementsEncoding (spanBytes s.mem input count.toNat).toByteArray
        (spanBytes final.mem output (count.toNat + 1)).toByteArray ∧
      final.mem.read64 (s.readReg64 .x2) = output + 1 + count ∧
      final.pc = s.readReg64 .lr ∧ final.sp = s.sp ∧ final.status = .Running ∧
      (ReturnOutside base s → ∃ steps log, Invocation base s final steps log ∧ steps ≤ 22 + 6 * count.toNat) ∧
      final.mem = (literalPayloadMemory (s.mem.write8 output (tagByte (count - 1)))
        input (output + 1) count.toNat).write64 (s.readReg64 .x2) (output + 1 + count) ∧
      final.readReg64 .x5 = output + 1 + count := by
  obtain ⟨final, trace, success, header, payload, cursor, ret, stack, live, invocation, memory, outReg⟩ :=
    positive_small_output loaded running pc descriptorRead lengthRead cursorRead
      count input output countValue inputValue outputValue positive small tagWrite tagOutsideCode
      layout tagApart cursorWrite cursorOutsideCode cursorApart
  let inputBytes := spanBytes s.mem input count.toNat
  let resultBytes := spanBytes final.mem output (count.toNat + 1)
  have emitted : resultBytes = literal inputBytes := by
    have dataEq : spanBytes final.mem (output + 1) count.toNat = inputBytes := by
      unfold spanBytes inputBytes
      apply congrArg List.ofFn
      funext i
      exact congrArg UInt8.ofBitVec (payload i.val i.isLt)
    rw [show resultBytes = _ from spanBytes_cons final.mem output count.toNat, dataEq]
    unfold literal
    rw [show inputBytes.length = count.toNat from spanBytes_length _ _ _, ← header]
    rfl
  have inputLength : inputBytes.length = count.toNat := spanBytes_length _ _ _
  have resultLength : resultBytes.length = count.toNat + 1 := spanBytes_length _ _ _
  have inputSize : inputBytes.toByteArray.size = count.toNat := by
    simp [ByteArray.size, inputLength]
  have resultSize : resultBytes.toByteArray.size = count.toNat + 1 := by
    simp [ByteArray.size, resultLength]
  have listRoundTrip (bytes : List UInt8) : bytes.toByteArray.toList = bytes := by
    rw [EthLib.Base.toList_eq_data_toList]
    simp
  refine ⟨final, trace, success, encoding_of_reads _ _ ?_ ?_, cursor, ret, stack, live, invocation, memory, outReg⟩
  · change Reads inputBytes.toByteArray.size resultBytes.toByteArray.toList [] inputBytes.toByteArray.toList
    rw [listRoundTrip, listRoundTrip, emitted, inputSize]
    exact reads_literal (by intro nil; rw [nil] at inputLength; simp at inputLength; omega)
      (by rw [inputLength]; omega) (by simp [inputLength])
  · change resultBytes.toByteArray.size ≤ SnappyReference.blockBound inputBytes.toByteArray.size
    rw [resultSize, inputSize]
    unfold SnappyReference.blockBound
    omega

end Snappy.CompressBlock.ARM64

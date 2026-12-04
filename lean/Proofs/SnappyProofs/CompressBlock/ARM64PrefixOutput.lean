import SnappyProofs.CompressBlock.ARM64CopyPath
import SnappyProofs.CompressBlock.Certificate

namespace Snappy.CompressBlock.ARM64

open Arm64 EthLib.Networking.Snappy
open EthLib.Networking.Proofs.Snappy.Encode

/-- Express a source slice at its actual address in the ARM memory
model, with the same order and bounds as EthLib's byte array slice. -/
theorem spanBytes_slice (m : Memory) (src : Addr) {n lo hi : Nat}
    (ordered : lo ≤ hi) (bounded : hi ≤ n) :
    ((spanBytes m src n).drop lo).take (hi - lo) =
      spanBytes m (src + BitVec.ofNat 64 lo) (hi - lo) := by
  have size (base : Addr) (count : Nat) : (spanBytes m base count).length = count := by simp [spanBytes]
  apply List.ext_getElem (by rw [List.length_take, List.length_drop, size, size]; omega)
  intro i left right
  simp only [List.getElem_take, List.getElem_drop, spanBytes, List.getElem_ofFn]
  rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat]

def referenceLiteral (input : ByteArray) (lo hi : Nat) : List UInt8 :=
  if lo < hi then literal ((input.toList.drop lo).take (hi - lo)) else []

theorem reference_literal_slice (m : Memory) (src : Addr) {n lo hi : Nat}
    (nonempty : lo < hi) (bounded : hi ≤ n) :
    referenceLiteral (spanBytes m src n).toByteArray lo hi =
      literal (spanBytes m (src + BitVec.ofNat 64 lo) (hi - lo)) := by
  unfold referenceLiteral
  have listBytes : (spanBytes m src n).toByteArray.toList = spanBytes m src n := by
    simp [EthLib.Base.toList_eq_data_toList]
  rw [ite_eq_left nonempty, listBytes, spanBytes_slice _ _ (by omega) bounded]

structure OutputPrefix (current : Memory) (output : Addr)
    (input emitted : ByteArray) (position : Nat) : Prop where
  written : spanBytes current output emitted.toList.length = emitted.toList
  valid : CertifiedPrefix input emitted position

theorem OutputPrefix.start (m : Memory) (output : Addr) (input : ByteArray) :
    OutputPrefix m output input ByteArray.empty 0 := by
  refine ⟨?_, CertifiedPrefix.start input⟩
  simp [spanBytes, EthLib.Base.toList_eq_data_toList]

theorem referenceLiteral.empty (input : ByteArray) (position : Nat) :
    referenceLiteral input position position = [] :=
  ite_eq_right (Nat.lt_irrefl position)

/-- The exact physical writes of one pending literal and following
copy establish the same decoding certificate at the next input position. -/
theorem OutputPrefix.advance {current final : Memory} {output : Addr}
    {input emitted : ByteArray} {lo hi offset length : Nat}
    (pref : OutputPrefix current output input emitted lo)
    (blockSize : input.size ≤ 65536)
    (ordered : lo ≤ hi) (fits : hi + length ≤ input.size)
    (minimum : 4 ≤ length) (positive : 0 < offset)
    (offsetFit : offset < copyTwoOffsetBound) (prior : offset ≤ hi)
    (matching : ∀ (j : Nat) (_ : hi ≤ j) (_ : j < hi + length)
      (h : j < input.toList.length) (h' : j - offset < input.toList.length),
      input.toList[j] = input.toList[j - offset])
    (written : WriteSpan current final (output + BitVec.ofNat 64 emitted.toList.length)
      (referenceLiteral input lo hi ++ referenceCopies offset length)) :
    OutputPrefix final output input
      (emitCopies offset (emitLiteral emitted input lo hi) length) (hi + length) := by
  have cert := pref.valid.advance ordered (by omega) fits minimum positive offsetFit prior matching
  have literalEquations : (emitLiteral emitted input lo hi).toList =
      emitted.toList ++ referenceLiteral input lo hi := by
    simp only [EthLib.Base.toList_eq_data_toList, referenceLiteral]
    exact toList_emitLiteral emitted (by omega)
  have copyEquations : (emitCopies offset (emitLiteral emitted input lo hi) length).toList =
      (emitted.toList ++ referenceLiteral input lo hi) ++ referenceCopies offset length := by
    unfold referenceCopies
    rw [← literalEquations]
    simpa only [EthLib.Base.toList_eq_data_toList] using toList_emitCopies offset (emitLiteral emitted input lo hi) length
  have sizeBytes (a : ByteArray) : a.toList.length = a.size := by
    rw [EthLib.Base.toList_eq_data_toList, Array.length_toList, ByteArray.size_data]
  have allBytes : emitted.toList.length + (referenceLiteral input lo hi ++ referenceCopies offset length).length ≤ 2 ^ 64 := by
    rw [← List.length_append, ← List.append_assoc, ← copyEquations, sizeBytes]
    have budget := cert.budget
    omega
  refine ⟨?_, cert⟩
  rw [copyEquations, List.append_assoc]
  exact written.extend pref.written allBytes

/-- After the remaining literal bytes are in their final locations,
the physical output span satisfies the pinned block reference. -/
theorem OutputPrefix.finish {current final : Memory} {output : Addr}
    {input emitted : ByteArray} {lo : Nat}
    (pref : OutputPrefix current output input emitted lo)
    (blockSize : input.size ≤ 65536)
    (literal : WriteSpan current final (output + BitVec.ofNat 64 emitted.toList.length)
      (referenceLiteral input lo input.size)) :
    let complete := emitLiteral emitted input lo input.size
    spanBytes final output complete.size = complete.toList ∧
      SnappyReference.blockElementsEncoding input complete := by
  let complete := emitLiteral emitted input lo input.size
  have content : complete.toList = emitted.toList ++ referenceLiteral input lo input.size := by
    simp only [complete, EthLib.Base.toList_eq_data_toList, referenceLiteral]
    exact toList_emitLiteral emitted (Nat.le_refl _)
  have length : complete.toList.length = complete.size := by
    rw [EthLib.Base.toList_eq_data_toList, Array.length_toList, ByteArray.size_data]
  have finalFits := final_literal_bound emitted input lo pref.valid.inRange pref.valid.budget
  unfold SnappyReference.blockBound at finalFits
  have room : emitted.toList.length + (referenceLiteral input lo input.size).length ≤ 2 ^ 64 := by
    rw [← List.length_append, ← content, length]
    unfold complete
    omega
  refine ⟨?_, pref.valid.finish (by omega)⟩
  rw [← length, content]
  exact literal.extend pref.written room

end Snappy.CompressBlock.ARM64

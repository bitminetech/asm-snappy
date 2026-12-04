import SnappyProofs.FrameUncompress.ARM64NonData
import SnappyProofs.FrameUncompress.ARM64ReaderSlice

namespace Snappy.FrameUncompress.ARM64

open Arm64
open Snappy.ReadLength.ARM64 (containsOffset)

set_option maxRecDepth 23000
set_option maxHeartbeats 6500000

theorem sourceBodyBytes {origin : Invocation} {used size : Nat} {rest : List UInt8}
    (_fits : used + 4 + size ≤ origin.bytes.size)
    (suffix : rest = (remainingBytes origin used).drop 4) :
    rest.take size = readChunkBytes origin (used + 4) size := by
  rw [suffix, remainingBytes, EthLib.Base.toList_eq_data_toList, List.drop_drop]
  exact rfl

theorem sourcePayloadBytes {origin : Invocation} {used size : Nat} {rest : List UInt8}
    (fits : used + 4 + size ≤ origin.bytes.size) (_room : 4 ≤ size)
    (suffix : rest = (remainingBytes origin used).drop 4) :
    (rest.take size).drop 4 = readChunkBytes origin (used + 8) (size - 4) := by
  rw [sourceBodyBytes fits suffix]
  simp only [readChunkBytes, List.drop_take, List.drop_drop]

theorem inputSliceByte {origin : Invocation} {position length : Nat}
    (fits : position + length ≤ origin.bytes.size) {i : Nat}
    (inside : i < (readChunkBytes origin position length).length) :
    (readChunkBytes origin position length)[i]'inside = origin.bytes[position + i]'(by
      have extent := dataSliceSize fits
      omega) := by
  simp only [readChunkBytes, List.getElem_take, List.getElem_drop, Array.getElem_toList]
  rfl

theorem expectedDigest {origin : Invocation} {used size : Nat} {rest : List UInt8}
    (entry : Entry origin) (fits : used + 4 + size ≤ origin.bytes.size) (room : 4 ≤ size)
    (suffix : rest = (remainingBytes origin used).drop 4) :
    ∃ a b c d : UInt8, (rest.take size).take 4 = [a,b,c,d] ∧
      origin.cpu.mem.read32 (origin.data + BitVec.ofNat 64 (used + 4)) = packedHeader a b c d := by
  let a := origin.bytes[used + 4]'(by omega)
  let b := origin.bytes[used + 4 + 1]'(by omega)
  let c := origin.bytes[used + 4 + 2]'(by omega)
  let d := origin.bytes[used + 4 + 3]'(by omega)
  let m := origin.cpu.mem
  let atSource := origin.data + BitVec.ofNat 64 (used + 4)
  have each (i : Nat) (w : i < 4) :
      m.read8 (atSource + BitVec.ofNat 64 i) = (origin.bytes[used + 4 + i]'(by omega)).toBitVec := by
    rw [show atSource + BitVec.ofNat 64 i = origin.data + BitVec.ofNat 64 (used + 4 + i) by
      rw [BitVec.ofNat_add, BitVec.add_assoc]]
    exact entry.stream _ (by omega)
  have first := each 0 (by decide)
  change m.read8 (atSource + 0#64) = a.toBitVec at first
  rw [BitVec.add_zero] at first
  have digest := headerRead m atSource a b c d first (each 1 (by decide)) (each 2 (by decide)) (each 3 (by decide))
  refine ⟨a, b, c, d, ?_, digest⟩
  have len := bodyExtent fits suffix
  apply List.ext_getElem
  · rw [List.length_take, len, Nat.min_eq_left room]
    rfl
  · intro i lhs rhs
    have width : i < 4 := rhs
    have one : ((rest.take size).take 4)[i]'lhs = origin.bytes[used + 4 + i]'(by omega) := by
      simp only [suffix, remainingBytes, EthLib.Base.toList_eq_data_toList,
        List.getElem_take, List.getElem_drop, Array.getElem_toList, Nat.add_assoc]
      rfl
    rw [one]
    have cases4 : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
    rcases cases4 with h | h | h | h <;> subst i <;> rfl

end Snappy.FrameUncompress.ARM64

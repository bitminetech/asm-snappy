import SnappyProofs.FrameUncompress.ARM64Image
import EthLib.Base.Proofs.ByteOrder

namespace Snappy.FrameUncompress.ARM64

open Arm64
open EthLib.Base.ByteOrder

def packedHeader (tag low middle high : UInt8) : BitVec 32 :=
  high.toBitVec ++ middle.toBitVec ++ low.toBitVec ++ tag.toBitVec

def bodyDigest (rest : List UInt8) : BitVec 32 :=
  packedHeader (rest[0]?.getD 0) (rest[1]?.getD 0) (rest[2]?.getD 0) (rest[3]?.getD 0)

theorem bodyDigestFields {rest : List UInt8} {size : Nat} (enough : 4 ≤ size) {a b c d : UInt8}
    (fields : (rest.take size).take 4 = [a, b, c, d]) : bodyDigest rest = packedHeader a b c d := by
  have taken : bodyDigest ((rest.take size).take 4) = bodyDigest rest := by
    simp only [List.take_take, Nat.min_eq_left enough, bodyDigest, List.getElem?_take,
      (show 0 < 4 from by decide), (show 1 < 4 from by decide), (show 2 < 4 from by decide),
      (show 3 < 4 from by decide), ite_true]
  rw [← taken, fields] <;> rfl

theorem headerRead (m : Memory) (base : Addr) (tag low middle high : UInt8)
    (a : m.read8 base = tag.toBitVec)
    (b : m.read8 (base + 1#64) = low.toBitVec)
    (c : m.read8 (base + 2#64) = middle.toBitVec)
    (d : m.read8 (base + 3#64) = high.toBitVec) :
    m.read32 base = packedHeader tag low middle high := by
  simp only [Memory.read32, BitVec.add_zero, a, b, c, d, packedHeader]

theorem headerValue (tag low middle high : UInt8) :
    (packedHeader tag low middle high).toNat = tag.toNat + 256 * ofLE #v[low, middle, high] := by
  have littleEndian : ofLE #v[low, middle, high] =
      low.toNat + 256 * (middle.toNat + 256 * high.toNat) := by
    rw [ofLE_eq_foldr]
    rfl
  rw [littleEndian]
  simp only [packedHeader, BitVec.toNat_append_eq_mul_add, UInt8.toNat_toBitVec]
  omega

theorem headerTag (tag low middle high : UInt8) :
    (packedHeader tag low middle high &&& 255#32).toNat = tag.toNat := by
  rw [BitVec.toNat_and, headerValue]
  change (tag.toNat + 256 * ofLE #v[low, middle, high]) &&& 255 = tag.toNat
  rw [show (255 : Nat) = 2 ^ 8 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]
  have fit : tag.toNat < 256 := tag.toBitVec.isLt
  omega

theorem headerLength (tag low middle high : UInt8) :
    (packedHeader tag low middle high >>> 8).toNat = ofLE #v[low, middle, high] := by
  rw [BitVec.toNat_ushiftRight, headerValue, Nat.shiftRight_eq_div_pow]
  have fit : tag.toNat < 256 := tag.toBitVec.isLt
  omega

theorem unskippableGuard (tag : BitVec 32) :
    (tag - 2#32).toNat ≤ 125 ↔ 2 ≤ tag.toNat ∧ tag.toNat < 128 := by
  by_cases enough : 2 ≤ tag.toNat
  · rw [BitVec.toNat_sub_of_le (show (2#32).toNat ≤ tag.toNat from enough)]
    change tag.toNat - 2 ≤ 125 ↔ 2 ≤ tag.toNat ∧ tag.toNat < 128
    omega
  · rw [BitVec.toNat_sub]
    change (2 ^ 32 - 2 + tag.toNat) % (2 ^ 32) ≤ 125 ↔ 2 ≤ tag.toNat ∧ tag.toNat < 128
    rw [Nat.mod_eq_of_lt (by omega)]
    omega

theorem advanceChunk (position count : Addr) (bound : position.toNat + 4 + count.toNat < 2 ^ 64) :
    (position + count + 4#64).toNat = position.toNat + 4 + count.toNat := by
  simp only [BitVec.toNat_add]
  change ((position.toNat + count.toNat) % (2 ^ 64) + 4) % (2 ^ 64) = _
  rw [Nat.mod_eq_of_lt (by omega : position.toNat + count.toNat < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
  omega

end Snappy.FrameUncompress.ARM64

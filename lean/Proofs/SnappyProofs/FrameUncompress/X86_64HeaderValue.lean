import SnappyProofs.FrameUncompress.X86_64Memory
import SnappyProofs.UncompressBlock.X86_64FieldValue
import EthLib.Base.Proofs.ByteList

namespace Snappy.FrameUncompress.X86_64

open X86
open EthLib.Base.ByteOrder
open Snappy.ReadLength.X86_64 (containsOffset)

theorem sourceByte {start : Invocation} (entry : Entry start) {memory : Mem} (frame : CellFrame start memory)
    (index : Nat) (inside : index < start.place.bytes.size) :
    memory.read (start.place.data + BitVec.ofNat 64 index) = (start.place.bytes[index]'inside).toBitVec := by
  have member : start.place.framedBytes ∈ start.place.borrowed := by simp [Placement.borrowed]
  have byte := containsOffset (entry.borrowedValid member) (offset := index) (width := 1)
    (by change index + 1 ≤ start.place.bytes.size; omega) (by decide)
  exact (frame _ (outsideWrites entry (List.mem_append_right _ member) byte)).trans (entry.stream index inside)

theorem sourceSlice {start : Invocation} (entry : Entry start) {memory : Mem} (frame : CellFrame start memory)
    {used count : Nat} (fits : used + count ≤ start.place.bytes.size) (small : count ≤ 8) :
    (memory.readN (start.place.data + BitVec.ofNat 64 used) count).toNat =
      ofLE ((start.place.bytes.toList.drop used).take count).toArray.toVector := by
  let bytes := (start.place.bytes.toList.drop used).take count
  have length : bytes.length = count := by
    simp only [bytes, List.length_take, List.length_drop, EthLib.Base.toList_eq_data_toList, Array.length_toList,
      ByteArray.size_data, Nat.min_eq_left (by omega : count ≤ start.place.bytes.size - used)]
  change (memory.readN (start.place.data + BitVec.ofNat 64 used) count).toNat = ofLE bytes.toArray.toVector
  have sameRead : memory.readN (start.place.data + BitVec.ofNat 64 used) count =
      memory.readN (start.place.data + BitVec.ofNat 64 used) bytes.length := by rw [length]
  rw [sameRead]
  apply Snappy.UncompressBlock.X86_64.readN_field _ _ bytes (by omega)
  intro i within
  have index : used + i < start.place.bytes.size := by omega
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, sourceByte entry frame (used + i) index]
  congr 1
  simp [bytes, EthLib.Base.toList_eq_data_toList, List.getElem_take, List.getElem_drop, Array.getElem_toList] <;> rfl

theorem headerFields (tag low middle high : UInt8) :
    ofLE [tag, low, middle, high].toArray.toVector = tag.toNat + 256 * ofLE #v[low, middle, high] := by
  rw [ofLE_toVector]
  have tail : ofLE #v[low, middle, high] = low.toNat + 256 * (middle.toNat + 256 * high.toNat) := by
    rw [ofLE_eq_foldr]
    rfl
  rw [tail]
  rfl

theorem headerValue {start : Invocation} (entry : Entry start) {memory : Mem} (frame : CellFrame start memory)
    {used : Nat} (fits : used + 4 ≤ start.place.bytes.size) {tag low middle high : UInt8} {rest : List UInt8}
    (data : start.place.bytes.toList.drop used = tag :: low :: middle :: high :: rest) :
    (memory.readSize .d (start.place.data + BitVec.ofNat 64 used)).toNat = tag.toNat + 256 * ofLE #v[low, middle, high] := by
  change (memory.readN (start.place.data + BitVec.ofNat 64 used) 4).toNat = _
  rw [sourceSlice entry frame fits (by decide), data]
  exact headerFields tag low middle high

theorem tagFromHeader (word : Val) {tag low middle high : UInt8}
    (native : word.toNat = tag.toNat + 256 * ofLE #v[low, middle, high]) :
    (word.truncate 8).toNat = tag.toNat := by
  change (word.setWidth 8).toNat = tag.toNat
  rw [BitVec.toNat_setWidth, native]
  have tagFits : tag.toNat < 256 := tag.toBitVec.isLt
  change (tag.toNat + 256 * ofLE #v[low, middle, high]) % 256 = tag.toNat
  omega

theorem chunkLengthFromHeader (word : Val) {tag low middle high : UInt8}
    (native : word.toNat = tag.toNat + 256 * ofLE #v[low, middle, high]) :
    (word >>> 8).toNat = ofLE #v[low, middle, high] := by
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, native]
  have tagFits : tag.toNat < 256 := tag.toBitVec.isLt
  change (tag.toNat + 256 * ofLE #v[low, middle, high]) / 256 = _
  omega

end Snappy.FrameUncompress.X86_64

import SnappyProofs.FrameUncompress.FramedLoop
import SnappyProofs.FrameUncompress.X86_64HeaderValue
import SnappyProofs.FrameUncompress.X86_64Identifier

namespace Snappy.FrameUncompress.X86_64

open X86
open EthLib.Base.ByteOrder
open Snappy.ReadLength.X86_64 (Region)

def inputPart (p : Placement) (atByte width : Nat) : List UInt8 :=
  (remaining p.bytes atByte).take width

theorem inputPartLength {p : Placement} {offset width : Nat} (fits : offset + width ≤ p.bytes.size) :
    (inputPart p offset width).length = width := by
  rw [inputPart, List.length_take, remainingSize, Nat.min_eq_left (by omega)]

theorem inputPartValues {p : Placement} {offset width : Nat} {i : Nat} {b : UInt8}
    (selected : (inputPart p offset width)[i]? = some b) :
    ∃ fits : offset + i < p.bytes.size, p.bytes[offset + i]'fits = b := by
  have valid := List.getElem?_eq_some_iff.mp selected
  obtain ⟨inside, same⟩ := valid
  have index : offset + i < p.bytes.size := by
    have length := List.length_take (l := remaining p.bytes offset) (i := width)
    change i < ((remaining p.bytes offset).take width).length at inside
    rw [length, remainingSize] at inside
    omega
  refine ⟨index, ?_⟩
  exact (show (inputPart p offset width)[i]'inside = p.bytes[offset + i]'index by
    simp [inputPart, remaining, EthLib.Base.toList_eq_data_toList, List.getElem_take, List.getElem_drop,
      Array.getElem_toList] <;> rfl).symm.trans same

private theorem containsMapped {region : Region} (limit : region.base.toNat + region.size ≤ 2 ^ 47)
    {offset width : Nat} (inside : offset + width ≤ region.size) :
    region.contains (region.base + BitVec.ofNat 64 offset) width := by
  change region.base.toNat ≤ (region.base + BitVec.ofNat 64 offset).toNat ∧ _
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : offset < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : region.base.toNat + offset < 2 ^ 64)]
  omega

set_option maxRecDepth 25000 in
theorem inputPartContains {start : Invocation} (entry : Entry start) {offset width : Nat}
    (fit : offset + width ≤ start.place.bytes.size) :
    start.place.framedBytes.contains (start.place.data + BitVec.ofNat 64 offset) width :=
  containsMapped (entry.mapped _ (List.mem_append_left _ (List.mem_append_right _
    (by simp [Placement.borrowed])))) fit

set_option maxRecDepth 25000 in
theorem outputPartContains {start : Invocation} (entry : Entry start) {offset width : Nat}
    (fits : 24 + offset + width ≤ start.place.capacity) :
    start.place.outputBytes.contains (start.place.output + 24#64 + BitVec.ofNat 64 offset) width := by
  rw [BitVec.add_assoc, ← show BitVec.ofNat 64 (24 + offset) = 24#64 + BitVec.ofNat 64 offset from
    BitVec.ofNat_add 24 offset]
  apply containsMapped (entry.mapped _ (List.mem_append_right _ (by simp [Placement.mutable])))
  exact Nat.le_trans fits (Nat.le_max_right 8 start.place.capacity)

theorem inputPartRead {start : Invocation} (entry : Entry start) {m : Mem} (memory : CellFrame start m)
    {offset width : Nat} (fits : offset + width ≤ start.place.bytes.size) (small : width ≤ 8) :
    (m.readN (start.place.data + BitVec.ofNat 64 offset) width).toNat =
      ofLE (inputPart start.place offset width).toArray.toVector :=
  sourceSlice entry memory fits small

theorem inputPartByte {start : Invocation} (entry : Entry start) {m : Mem} (memory : CellFrame start m)
    {offset width : Nat} {i : Nat} (inPart : i < (inputPart start.place offset width).length) :
    m.read (start.place.data + BitVec.ofNat 64 offset + BitVec.ofNat 64 i) =
      ((inputPart start.place offset width)[i]'inPart).toBitVec := by
  obtain ⟨inside, value⟩ := inputPartValues (List.getElem?_eq_getElem inPart)
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, sourceByte entry memory _ inside, value]

theorem dataTail {p : Placement} {offset n : Nat} :
    (inputPart p offset n).drop 4 = inputPart p (offset + 4) (n - 4) := by
  rw [inputPart, inputPart, List.drop_take, remaining, remaining, List.drop_drop]

end Snappy.FrameUncompress.X86_64

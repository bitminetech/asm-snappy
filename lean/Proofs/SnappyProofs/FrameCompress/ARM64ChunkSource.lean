import SnappyProofs.FrameCompress.ARM64Start
import SnappyProofs.FrameCompress.ARM64Checksum

namespace Snappy.FrameCompress.ARM64

open Arm64 SnappyProofs.ARM64Memory
open EthLib.Base

def sourceOffset (place : Placement) (offset : Nat) : Addr :=
  place.source.base + BitVec.ofNat 64 offset

def chunkBytes (input : ByteArray) (position width : Nat) : ByteArray :=
  ((input.toList.drop position).take width).toByteArray

theorem chunkBytes_size {input : ByteArray} {position width : Nat} (fits : position + width ≤ input.size) :
    (chunkBytes input position width).size = width := by
  simp only [chunkBytes, List.size_toByteArray, List.length_take, List.length_drop,
    EthLib.Base.toList_eq_data_toList, Array.length_toList, ByteArray.size_data]
  omega

structure SourceContent (place : Placement) (memory : Memory) : Prop where
  read : ∀ index b, place.input.toList[index]? = some b →
    memory.canRead (sourceOffset place index) 1 = true
  cell : ∀ index b, place.input.toList[index]? = some b →
    memory.read8 (sourceOffset place index) = b.toBitVec

theorem Entry.source_content {start : Invocation} (entry : Entry start) :
    SourceContent start.place start.cpu.mem :=
  ⟨fun i b h => (entry.data i b h).1, fun i b h => (entry.data i b h).2⟩

theorem SourceContent.preserve {place : Placement} {start finish : Memory}
    (content : SourceContent place start)
    (perm : ∀ a, finish.perm a = start.perm a)
    (same : ∀ i < place.input.size, finish.cells (sourceOffset place i) = start.cells (sourceOffset place i)) :
    SourceContent place finish := by
  have readable (i : Nat) (b : UInt8) (has : place.input.toList[i]? = some b) : i < place.input.size := by
    have inList : i < place.input.toList.length := (List.getElem?_eq_some_iff.mp has).choose
    simpa only [EthLib.Base.toList_eq_data_toList, Array.length_toList, ByteArray.size_data] using inList
  constructor
  · intro i b has
    apply readable_of_window perm _ (content.read i b has)
    intro offset within
    obtain rfl : offset = 0 := by omega
    simpa using same i (readable i b has)
  · intro i b has
    simpa only [Memory.read8, same i (readable i b has)] using content.cell i b has

private theorem payload_by_index {m : Memory} {a : Addr} {bytes : List UInt8}
    (bytesAt : ∀ i b, bytes[i]? = some b → m.canRead (a + BitVec.ofNat 64 i) 1 = true ∧
      m.read8 (a + BitVec.ofNat 64 i) = b.toBitVec) :
    Snappy.Crc32c.ARM64.Payload m a bytes := by
  induction bytes generalizing a with
  | nil => trivial
  | cons b rest ih =>
    have front := bytesAt 0 b rfl
    simp only [BitVec.add_zero] at front
    refine ⟨front.1, front.2, ih ?_⟩
    intro j x get
    have next := bytesAt (1 + j) x (by
      rw [Nat.add_comm]
      simpa using get)
    simpa only [BitVec.ofNat_add, ← BitVec.add_assoc] using next

theorem SourceContent.payload {place : Placement} {memory : Memory} (content : SourceContent place memory)
    (position width : Nat) :
    Snappy.Crc32c.ARM64.Payload memory (sourceOffset place position)
      (chunkBytes place.input position width).data.toList := by
  rw [chunkBytes, List.toList_data_toByteArray]
  apply payload_by_index
  intro index b has
  have inSlice : index < ((place.input.toList.drop position).take width).length :=
    (List.getElem?_eq_some_iff.mp has).choose
  have fits : index < width := by
    rw [List.length_take] at inSlice
    omega
  have get : place.input.toList[position + index]? = some b := by
    simpa [List.getElem?_take, fits, List.getElem?_drop] using has
  have data := And.intro (content.read _ _ get) (content.cell _ _ get)
  simpa only [sourceOffset, BitVec.ofNat_add, ← BitVec.add_assoc] using data

theorem canRead_of_points {m : Memory} {base : Addr} {size : Nat}
    (bytes : ∀ i < size, m.canRead (base + BitVec.ofNat 64 i) 1 = true) :
    m.canRead base size = true := by
  induction size generalizing base with
  | zero => rfl
  | succ size ih =>
    have first : m.canRead base 1 = true := by simpa using bytes 0 (by omega)
    have rest : m.canRead (base + 1#64) size = true := by
      apply ih
      intro i inside
      have atByte := bytes (1 + i) (by omega)
      simpa only [BitVec.ofNat_add, ← BitVec.add_assoc] using atByte
    simp only [Memory.canRead, Memory.allPerm, Memory.allNoLazyFree, Bool.and_true, Bool.and_eq_true] at first
    simp only [Memory.canRead, Bool.and_eq_true] at rest
    simp [Memory.canRead, Memory.allPerm, Memory.allNoLazyFree, first.1, first.2, rest.1, rest.2]

theorem SourceContent.read_span {place : Placement} {memory : Memory} (content : SourceContent place memory)
    (position size : Nat) (fits : position + size ≤ place.input.size) :
    memory.canRead (sourceOffset place position) size = true := by
  apply canRead_of_points
  intro i within
  have inList : position + i < place.input.toList.length := by
    rw [EthLib.Base.toList_eq_data_toList, Array.length_toList, ByteArray.size_data]
    omega
  have same := content.read (position + i) _ (List.getElem?_eq_getElem inList)
  simpa only [sourceOffset, BitVec.ofNat_add, ← BitVec.add_assoc] using same

end Snappy.FrameCompress.ARM64

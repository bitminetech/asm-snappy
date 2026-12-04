import SnappyProofs.FrameCompress.X86_64Entry
import SnappyProofs.Crc32c.X86_64Memory

namespace Snappy.FrameCompress.X86_64

open X86
open Snappy.CompressBlock.X86_64 (Extent ContainsByte preserve_read_outside_writeN)

def CellsOutside (before after : Mem) (allowed : Val → Prop) : Prop :=
  ∀ a, ¬allowed a → after.read a = before.read a

theorem CellsOutside.trans {m n t : Mem} {scope : Val → Prop}
    (a : CellsOutside m n scope) (b : CellsOutside n t scope) : CellsOutside m t scope :=
  fun addr disjoint => (b addr disjoint).trans (a addr disjoint)

theorem CellsOutside.store {m : Mem} {allowed : Val → Prop} {src value : Val} {width : Size}
    (within : ∀ a, ContainsByte src width.bytes a → allowed a) :
    CellsOutside m (m.writeSize width src value) allowed :=
  fun a outside => preserve_read_outside_writeN _ _ _ _ _ (fun touch => outside (within a touch))

theorem CellsOutside.wrapper {p : Placement} {before after : Mem} {allowed : Val → Prop}
    (same : CellsOutside before after allowed) (image : ImageLoaded p.code before)
    (outside : ∀ a, p.wrapper.contains a → ¬allowed a) : ImageLoaded p.code after := by
  intro site member
  refine Eq.trans ?_ (image site member)
  unfold Snappy.CompressBlock.X86_64.Site.bytesAt
  apply List.map_congr_left
  intro i hi
  have fit := (site_fits site member).1
  have index := List.mem_range.mp hi
  rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat]
  exact congrArg UInt8.ofBitVec (same _ (outside _ ⟨site.offset + i, by change _ < 478; omega, rfl⟩))

theorem CellsOutside.encoder {p : Placement} {before after : Mem} {allowed : Val → Prop}
    (same : CellsOutside before after allowed)
    (image : Snappy.CompressBlock.X86_64.ImageLoaded (blockBase p.code) before)
    (outside : ∀ a, p.encoder.contains a → ¬allowed a) :
    Snappy.CompressBlock.X86_64.ImageLoaded (blockBase p.code) after := by
  intro site member
  refine Eq.trans ?_ (image site member)
  unfold Snappy.CompressBlock.X86_64.Site.bytesAt
  apply List.map_congr_left
  intro i hi
  have fit := Snappy.CompressBlock.X86_64.siteBound member
  have index := List.mem_range.mp hi
  rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat]
  exact congrArg UInt8.ofBitVec (same _ (outside _ ⟨site.offset + i, by change _ < 864; omega, rfl⟩))

private theorem crc_code_extent : ∀ site ∈ Snappy.Crc32c.X86_64.sites,
    site.offset + site.bytes.length ≤ 68 := by decide +kernel

private theorem crc_table_base (p : Placement) :
    crcBase p.code + BitVec.ofNat 64 Snappy.Crc32c.X86_64.tableOffset = p.table.base := by
  change crcBase p.code + BitVec.ofNat 64 Snappy.Crc32c.X86_64.tableOffset = p.code + 1048#64
  unfold crcBase Snappy.Crc32c.X86_64.tableOffset
  bv_omega

theorem CellsOutside.checksum {p : Placement} {before after : Mem} {allowed : Val → Prop}
    (same : CellsOutside before after allowed)
    (image : Snappy.Crc32c.X86_64.ImageLoaded (crcBase p.code) before)
    (outside : ∀ a, p.checksum.contains a → ¬allowed a)
    (table : ∀ a, p.table.contains a → ¬allowed a) :
    Snappy.Crc32c.X86_64.ImageLoaded (crcBase p.code) after := by
  constructor
  · intro site member
    refine Eq.trans ?_ (image.code site member)
    unfold Snappy.Crc32c.X86_64.Site.bytesAt
    apply List.map_congr_left
    intro i hi
    have fit := crc_code_extent site member
    have index := List.mem_range.mp hi
    rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat]
    exact congrArg UInt8.ofBitVec (same _ (outside _ ⟨site.offset + i, by change _ < 68; omega, rfl⟩))
  · intro index
    refine Eq.trans ?_ (image.table index)
    apply Mem.readN_congr
    intro i hi
    change i < 4 at hi
    apply same
    apply table
    refine ⟨4 * index.val + i, by change _ < 1024; omega, ?_⟩
    rw [BitVec.ofNat_add, ← BitVec.add_assoc, crc_table_base, BitVec.add_assoc, BitVec.ofNat_add_ofNat]

theorem CellsOutside.payload {s : Invocation} {before after : Mem} {allowed : Val → Prop}
    (same : CellsOutside before after allowed)
    (input : ∀ i b, s.place.input.toList[i]? = some b →
      before.read (s.place.source + BitVec.ofNat 64 i) = b.toBitVec)
    (outside : ∀ a, s.place.payload.contains a → ¬allowed a) :
    ∀ i b, s.place.input.toList[i]? = some b →
      after.read (s.place.source + BitVec.ofNat 64 i) = b.toBitVec := by
  intro i b read
  have length : s.place.input.toList.length = s.place.input.size := by
    rw [EthLib.Base.toList_eq_data_toList, Array.length_toList, ByteArray.size_data]
  have index : i < s.place.input.size := by
    obtain ⟨inside, _⟩ := List.getElem?_eq_some_iff.mp read
    omega
  exact (same _ (outside _ ⟨i, index, rfl⟩)).trans (input i b read)

end Snappy.FrameCompress.X86_64

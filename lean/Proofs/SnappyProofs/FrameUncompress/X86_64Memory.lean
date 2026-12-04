import SnappyProofs.FrameUncompress.X86_64Expected
import SnappyProofs.FrameUncompress.X86_64Linked
import SnappyProofs.UncompressBlock.X86_64Memory

namespace Snappy.FrameUncompress.X86_64

open X86
open Snappy.ReadLength.X86_64 (Access Region Site containsOffset distinctAddresses)

def CellFrame (start : Invocation) (m : Mem) : Prop :=
  ∀ a, ¬Within start.place.mutable a → m.read a = start.cpu.mem.read a

def StackFrame (start : Invocation) (m : Mem) : Prop :=
  ∀ a, ¬start.place.scratch.contains a 1 → m.read a = start.cpu.mem.read a

theorem initialFrame (start : Invocation) : StackFrame start start.cpu.mem := fun _ _ => rfl

theorem StackFrame.cells {start : Invocation} {m : Mem} (frame : StackFrame start m) : CellFrame start m := by
  intro a outside
  exact frame a (fun inside => outside ⟨start.place.scratch, by simp [Placement.mutable], inside⟩)

theorem Entry.borrowedValid {start : Invocation} (entry : Entry start) {region : Region}
    (member : region ∈ start.place.borrowed) : region.valid :=
  mappedValid (entry.mapped region (List.mem_append_left _ (List.mem_append_right _ member)))

theorem Entry.mutableValid {start : Invocation} (entry : Entry start) {region : Region}
    (member : region ∈ start.place.mutable) : region.valid :=
  mappedValid (entry.mapped region (List.mem_append_right _ member))

theorem laneInRegion {r : Region} (valid : r.valid) {base : Val} {width i : Nat}
    (area : r.contains base width) (within : i < width) : r.contains (base + BitVec.ofNat 64 i) 1 := by
  have ends := valid.1
  obtain ⟨lo, hi⟩ := area
  show r.base.toNat ≤ (base + BitVec.ofNat 64 i).toNat ∧
    (base + BitVec.ofNat 64 i).toNat + 1 ≤ r.base.toNat + r.size
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : base.toNat + i < 2 ^ 64)]
  omega

theorem outsideWrites {start : Invocation} (entry : Entry start) {region : Region}
    (borrowed : region ∈ start.place.codeRegions ++ start.place.borrowed) {address : Val}
    (within : region.contains address 1) : ¬Within start.place.mutable address := by
  rintro ⟨other, member, overlap⟩
  exact distinctAddresses (entry.disjointWrites other member region borrowed) overlap within

theorem storeOutside (m : Mem) {region : Region} (valid : region.valid) {address : Val} {size : Size}
    (write : region.contains address size.bytes) (value : Val) {a : Val} (outside : ¬region.contains a 1) :
    (m.writeSize size address value).read a = m.read a := by
  have untouched : ¬Snappy.UncompressBlock.X86_64.Region address size.bytes a := by
    rintro ⟨i, bound, rfl⟩
    exact outside (laneInRegion valid write bound)
  exact Snappy.UncompressBlock.X86_64.read_writeN_outside m address a value size.bytes untouched

theorem CellFrame.store {start : Invocation} {m : Mem} (preserves : CellFrame start m) (entry : Entry start)
    {region : Region} (own : region ∈ start.place.mutable) {address : Val} {size : Size}
    (write : region.contains address size.bytes) (value : Val) : CellFrame start (m.writeSize size address value) := by
  intro a outside
  exact (storeOutside m (entry.mutableValid own) write value (fun inside => outside ⟨region, own, inside⟩)).trans
    (preserves a outside)

theorem StackFrame.store {start : Invocation} {m : Mem} (preserves : StackFrame start m) (entry : Entry start)
    {address : Val} {size : Size} (write : start.place.scratch.contains address size.bytes) (value : Val) :
    StackFrame start (m.writeSize size address value) := by
  intro a outside
  exact (storeOutside m (entry.mutableValid (by simp [Placement.mutable])) write value outside).trans (preserves a outside)

theorem StackFrame.read {start : Invocation} {m : Mem} (frame : StackFrame start m) {region : Region}
    (valid : region.valid) (apart : start.place.scratch.disjoint region) {address : Val} {size : Size}
    (range : region.contains address size.bytes) : m.readSize size address = start.cpu.mem.readSize size address := by
  apply Mem.readN_congr
  intro i bound
  exact frame _ (fun inside => distinctAddresses apart inside (laneInRegion valid range bound))

theorem CellFrame.wrapperImage {start : Invocation} {m : Mem} (preserves : CellFrame start m) (entry : Entry start) :
    ImageLoaded start.place.code m := by
  intro site member
  rw [← entry.wrapper site member]
  unfold Site.bytesAt
  simp only [List.length_map, List.length_range]
  apply List.map_congr_left
  intro i index
  simp only [List.mem_range] at index
  have checked := siteFits site member
  have code : start.place.wrapperCode ∈ start.place.codeRegions := by simp [Placement.codeRegions]
  have atByte := containsOffset (entry.codeValid code) (offset := site.offset + i) (width := 1)
    (by change site.offset + i + 1 ≤ 567; omega) (by decide)
  rw [BitVec.ofNat_add, ← BitVec.add_assoc] at atByte
  congr 1
  exact preserves _ (outsideWrites entry (List.mem_append_left _ code) atByte)

theorem CellFrame.borrowedRead {start : Invocation} {m : Mem} (preserves : CellFrame start m) (entry : Entry start)
    {region : Region} (borrowed : region ∈ start.place.borrowed) {address : Val} {size : Size}
    (within : region.contains address size.bytes) : m.readSize size address = start.cpu.mem.readSize size address := by
  apply Mem.readN_congr
  intro i bound
  exact preserves _ (outsideWrites entry (List.mem_append_right _ borrowed) (laneInRegion (entry.borrowedValid borrowed) within bound))

end Snappy.FrameUncompress.X86_64

import SnappyProofs.FrameCompress.ARM64ChunkSource

namespace Snappy.FrameCompress.ARM64

open Arm64 SnappyProofs.ARM64Memory
open Snappy.ReadLength.ARM64 (Region)

structure Protected (initial : Invocation) (memory : Memory) : Prop where
  permissions : ∀ a, memory.perm a = initial.cpu.mem.perm a
  bytes : ∀ r ∈ borrowed initial.place, ∀ offset < r.size,
    memory.cells (r.base + BitVec.ofNat 64 offset) = initial.cpu.mem.cells (r.base + BitVec.ofNat 64 offset)

theorem Protected.initial (s : Invocation) : Protected s s.cpu.mem :=
  ⟨fun _ => rfl, fun _ _ _ _ => rfl⟩

theorem Protected.source {s : Invocation} {memory : Memory} (kept : Protected s memory) (entry : Entry s) :
    SourceContent s.place memory := by
  apply entry.source_content.preserve kept.permissions
  intro i within
  exact kept.bytes s.place.source (by simp [borrowed]) i (by have := entry.inputFits; omega)

private theorem sameWord32 {m n : Memory} {base : Addr}
    (bytes : ∀ offset < 4, m.cells (base + BitVec.ofNat 64 offset) = n.cells (base + BitVec.ofNat 64 offset)) :
    m.read32 base = n.read32 base := by
  simp only [Memory.read32, Memory.read8, bytes 0 (by decide), bytes 1 (by decide),
    bytes 2 (by decide), bytes 3 (by decide)]

private theorem Protected.word {s : Invocation} {memory : Memory} (kept : Protected s memory)
    {r : Region} (member : r ∈ borrowed s.place) (position : Nat) (fits : position + 4 ≤ r.size) :
    ∀ i < 4, memory.cells (r.base + BitVec.ofNat 64 position + BitVec.ofNat 64 i) =
      s.cpu.mem.cells (r.base + BitVec.ofNat 64 position + BitVec.ofNat 64 i) := by
  intro i lane
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact kept.bytes r member (position + i) (by omega)

theorem Protected.wrapper_image {s : Invocation} {memory : Memory}
    (kept : Protected s memory) (entry : Entry s) : Loaded s.place.code memory := by
  refine entry.image.cells kept.permissions ?_
  intro site lane inside
  have atSite : site.val < 120 := site.isLt
  exact kept.word (r := wrapperRegion s.place) (by simp [borrowed, executable])
    (4 * site.val) (by change 4 * site.val + 4 ≤ 480; omega) lane inside

theorem Protected.callee_images {s : Invocation} {memory : Memory}
    (kept : Protected s memory) (callees : CalleeImages s.place s.cpu.mem) :
    CalleeImages s.place memory := by
  constructor
  · constructor
    · intro i
      have site : i.val < 20 := i.isLt
      have h := callees.crc.code i
      let region := crcRegion s.place
      have bytes := kept.word (r := region) (by simp [region, borrowed, executable]) (4 * i.val)
        (by change 4 * i.val + 4 ≤ 80; omega)
      refine ⟨h.1, ?_, (sameWord32 bytes).trans h.2.2⟩
      exact (allPerm_eq kept.permissions _ _ _).trans h.2.1
    · intro i
      have index := i.isLt
      have old := callees.crc.table i
      let region := crcTableRegion s.place
      have addr : crcBase s.place.code + BitVec.ofNat 64 (Snappy.Crc32c.ARM64.tableOffset + 4 * i.val) =
          region.base + BitVec.ofNat 64 (4 * i.val) := by
        rw [BitVec.ofNat_add, ← BitVec.add_assoc, crc_table_base]
        rfl
      have bytes := kept.word (r := region) (by simp [region, borrowed]) (4 * i.val)
        (by change 4 * i.val + 4 ≤ 1024; omega)
      have same : ∀ lane < 4,
          memory.cells (crcBase s.place.code + BitVec.ofNat 64 (Snappy.Crc32c.ARM64.tableOffset + 4 * i.val) +
            BitVec.ofNat 64 lane) =
          s.cpu.mem.cells (crcBase s.place.code + BitVec.ofNat 64 (Snappy.Crc32c.ARM64.tableOffset + 4 * i.val) +
            BitVec.ofNat 64 lane) := by
        intro lane fits
        rw [addr]
        exact bytes lane fits
      exact ⟨old.1, readable_of_window kept.permissions same old.2.1, (sameWord32 same).trans old.2.2⟩
  · intro i
    have site : i.val < 206 := i.isLt
    have h := callees.block i
    let region := blockRegion s.place
    have bytes := kept.word (r := region) (by simp [region, borrowed, executable]) (4 * i.val)
      (by change 4 * i.val + 4 ≤ 824; omega)
    refine ⟨h.1, ?_, (sameWord32 bytes).trans h.2.2⟩
    exact (allPerm_eq kept.permissions _ _ _).trans h.2.1

theorem Protected.store {s : Invocation} {memory : Memory} (kept : Protected s memory)
    (entry : Entry s) (r : Region) (valid : r.valid)
    (apart : ∀ borrowedRegion ∈ borrowed s.place, r.disjoint borrowedRegion)
    (offset : Nat) (width : MemWidth) (fits : offset + width.bytes ≤ r.size) (value : Addr) :
    Protected s (memory.writeSized width (r.base + BitVec.ofNat 64 offset) value) := by
  refine ⟨fun a => (sized_permissions _ _ _ _ a).trans (kept.permissions a), ?_⟩
  intro immutable membership lane within
  have disjoint : ∀ i < width.bytes, immutable.base + BitVec.ofNat 64 lane ≠
      r.base + BitVec.ofNat 64 offset + BitVec.ofNat 64 i := by
    intro i inStore
    have immutableValid := entry.region_valid immutable (List.mem_append_left _ membership)
    rw [BitVec.add_assoc r.base, ← BitVec.ofNat_add]
    exact Ne.symm (Snappy.GetUncompressedLength.ARM64.disjointOffsets valid immutableValid
      (apart immutable membership) (i := offset + i) (by omega) within)
  exact (sized_outside _ _ _ _ _ disjoint).trans (kept.bytes immutable membership lane within)

theorem Entry.prologue_protected {s : Invocation} (entry : Entry s) :
    Protected s (Snappy.GetUncompressedLength.ARM64.prelude s.cpu).mem := by
  constructor
  · intro a
    rw [Snappy.GetUncompressedLength.ARM64.prelude_stack_stores]
    exact Snappy.GetUncompressedLength.ARM64.storeStack_permissions _ _ _ a
  · intro r member i within
    exact entry.prelude_cell r (List.mem_append_left _ member) within

end Snappy.FrameCompress.ARM64

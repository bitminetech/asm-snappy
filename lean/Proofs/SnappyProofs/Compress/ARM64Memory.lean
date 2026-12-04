import SnappyProofs.Compress.ARM64Entry
import SnappyProofs.Compress.ARM64VarintLoop
import SnappyProofs.GetUncompressedLength.ARM64Invocation

namespace Snappy.Compress.ARM64

open Arm64 SnappyProofs.ARM64Memory
open Snappy.ReadLength.ARM64 (Region)
open Snappy.GetUncompressedLength.ARM64 (disjointOffsets)
open Snappy.CompressBlock.ARM64 (InExtent)

def RegionByte (r : Region) (address : Addr) : Prop := InExtent r.base r.size address

def CapacityByte (r : Region) (capacity : Nat) (a : Addr) : Prop :=
  ∃ i, 8 ≤ i ∧ i < capacity ∧ a = r.base + BitVec.ofNat 64 i

def WritableByte (s : Invocation) (a : Addr) : Prop :=
  RegionByte (frameRegion s) a ∨ CapacityByte s.place.scratch s.place.scratchCapacity a ∨
    CapacityByte s.place.target s.place.outputCapacity a

theorem RegionByte.separate {left right : Region} (validLeft : left.valid) (validRight : right.valid)
    (apart : left.disjoint right) {a : Addr} (l : RegionByte left a) (r : RegionByte right a) : False := by
  obtain ⟨i, hi, leftAddr⟩ := l
  obtain ⟨j, hj, rightAddr⟩ := r
  exact disjointOffsets validLeft validRight apart hi hj (leftAddr.symm.trans rightAddr)

theorem CapacityByte.inRegion {r : Region} {size : Nat} {a : Addr} (fits : size ≤ r.size)
    (byte : CapacityByte r size a) : RegionByte r a := by
  obtain ⟨i, _, hi, addr⟩ := byte
  exact ⟨i, by omega, addr⟩

theorem CapacityByte.afterHeader {r : Region} {size : Nat} (valid : r.valid)
    (fits : size ≤ r.size) (header : 8 ≤ r.size) {a : Addr}
    (byte : CapacityByte r size a) (initial : InExtent r.base 8 a) : False := by
  obtain ⟨i, later, inside, addrI⟩ := byte
  obtain ⟨j, early, addrJ⟩ := initial
  have equal := (BitVec.add_right_inj r.base).mp (addrI.symm.trans addrJ)
  have natural := congrArg BitVec.toNat equal
  unfold Region.valid at valid
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i < 2^64),
    Nat.mod_eq_of_lt (by omega : j < 2^64)] at natural
  omega

theorem Entry.borrowed_valid {s : Invocation} (entry : Entry s) (r : Region) (member : r ∈ borrowed s) :
    r.valid := entry.mapped r (List.mem_append_left _ member)

theorem Entry.frame_valid {s : Invocation} (entry : Entry s) : (frameRegion s).valid :=
  entry.mapped _ (by simp [exclusivelyOwned])

theorem Entry.scratch_valid {s : Invocation} (entry : Entry s) : s.place.scratch.valid :=
  entry.mapped _ (by simp [exclusivelyOwned])

theorem Entry.target_valid {s : Invocation} (entry : Entry s) : s.place.target.valid :=
  entry.mapped _ (by simp [exclusivelyOwned])

theorem Entry.borrow_immutable {s : Invocation} (entry : Entry s) {r : Region} (member : r ∈ borrowed s)
    {a : Addr} (b : RegionByte r a) : ¬ WritableByte s a := by
  have valid := entry.borrowed_valid r member
  rintro (stack | table | target)
  · exact RegionByte.separate entry.frame_valid valid (entry.stackSeparate r (List.mem_append_left _ member)) stack b
  · exact RegionByte.separate entry.scratch_valid valid (entry.scratchSeparate r (List.mem_append_left _ member))
      (CapacityByte.inRegion entry.scratchFits table) b
  · exact RegionByte.separate entry.target_valid valid (entry.outputSeparate r member)
      (CapacityByte.inRegion entry.capacityFits target) b

theorem Entry.targetHeader_immutable {s : Invocation} (entry : Entry s) {a : Addr}
    (b : InExtent s.place.target.base 8 a) : ¬ WritableByte s a := by
  have byte : RegionByte s.place.target a := by
    obtain ⟨i, inside, addr⟩ := b
    exact ⟨i, by have := entry.outputHeaderSpace; omega, addr⟩
  rintro (stack | table | output)
  · exact RegionByte.separate entry.frame_valid entry.target_valid
      (entry.stackSeparate _ (by simp)) stack byte
  · exact RegionByte.separate entry.scratch_valid entry.target_valid
      (entry.scratchSeparate _ (by simp)) (CapacityByte.inRegion entry.scratchFits table) byte
  · exact CapacityByte.afterHeader entry.target_valid entry.capacityFits entry.outputHeaderSpace output b

theorem Entry.scratchHeader_immutable {s : Invocation} (entry : Entry s) {a : Addr}
    (b : InExtent s.place.scratch.base 8 a) : ¬ WritableByte s a := by
  have byte : RegionByte s.place.scratch a := by
    obtain ⟨i, inside, addr⟩ := b
    exact ⟨i, by have := entry.scratchHeaderSpace; omega, addr⟩
  rintro (stack | table | output)
  · exact RegionByte.separate entry.frame_valid entry.scratch_valid
      (entry.stackSeparate _ (by simp)) stack byte
  · exact CapacityByte.afterHeader entry.scratch_valid entry.scratchFits entry.scratchHeaderSpace table b
  · exact RegionByte.separate entry.scratch_valid entry.target_valid
      (entry.scratchSeparate _ (by simp)) byte (CapacityByte.inRegion entry.capacityFits output)

structure MemoryKept (s : Invocation) (memory : Memory) : Prop where
  permissions : ∀ a, memory.perm a = s.cpu.mem.perm a
  cells : ∀ a, ¬ WritableByte s a → memory.cells a = s.cpu.mem.cells a

theorem MemoryKept.initial (s : Invocation) : MemoryKept s s.cpu.mem :=
  ⟨fun _ => rfl, fun _ _ => rfl⟩

theorem MemoryKept.advance {s : Invocation} {memory next : Memory} (old : MemoryKept s memory)
    (permission : ∀ a, next.perm a = memory.perm a)
    (outside : ∀ a, ¬ WritableByte s a → next.cells a = memory.cells a) : MemoryKept s next :=
  ⟨fun a => (permission a).trans (old.permissions a), fun a unchanged => (outside a unchanged).trans (old.cells a unchanged)⟩

theorem MemoryKept.store {s : Invocation} {memory : Memory} (old : MemoryKept s memory)
    (width : MemWidth) (dest value : Addr)
    (admits : ∀ i < width.bytes, WritableByte s (dest + BitVec.ofNat 64 i)) :
    MemoryKept s (memory.writeSized width dest value) :=
  old.advance (sized_permissions memory width dest value) fun address immutable =>
    sized_outside memory width dest value address fun i within eq =>
      immutable (eq.symm ▸ admits i within)

theorem MemoryKept.borrow_window {s : Invocation} {memory : Memory} (kept : MemoryKept s memory)
    (entry : Entry s) {r : Region} (member : r ∈ borrowed s) (offset width : Nat)
    (fits : offset + width ≤ r.size) :
    ∀ i < width, memory.cells (r.base + BitVec.ofNat 64 offset + BitVec.ofNat 64 i) =
      s.cpu.mem.cells (r.base + BitVec.ofNat 64 offset + BitVec.ofNat 64 i) := by
  intro i within
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact kept.cells _ (entry.borrow_immutable member ⟨offset + i, by omega, rfl⟩)

theorem MemoryKept.wrapper_image {s : Invocation} {memory : Memory} (kept : MemoryKept s memory)
    (entry : Entry s) : Loaded s.cpu.pc memory := by
  refine loaded_of_cells entry.wrappers kept.permissions ?_
  intro site lane inside
  have limits := site.isLt
  exact kept.borrow_window entry (r := wrapperRegion s) (by simp [borrowed])
    (4 * site.val) 4 (by unfold wrapperRegion; dsimp; omega) lane inside

theorem MemoryKept.block_image {s : Invocation} {memory : Memory} (kept : MemoryKept s memory)
    (entry : Entry s) : Snappy.CompressBlock.ARM64.HasImage (blockBase s.cpu.pc) memory := by
  intro site
  obtain ⟨aligned, fetchable, word⟩ := entry.blocks site
  have limits := site.isLt
  have bytes := kept.borrow_window entry (r := blockRegion s) (by simp [borrowed])
    (4 * site.val) 4 (by unfold blockRegion; dsimp; omega)
  change (∀ i < 4, memory.cells (blockBase s.cpu.pc + BitVec.ofNat 64 (4 * site.val) + BitVec.ofNat 64 i) =
    s.cpu.mem.cells (blockBase s.cpu.pc + BitVec.ofNat 64 (4 * site.val) + BitVec.ofNat 64 i)) at bytes
  refine ⟨aligned, (allPerm_eq kept.permissions _ _ _).trans fetchable, ?_⟩
  exact (show memory.read32 (blockBase s.cpu.pc + BitVec.ofNat 64 (4 * site.val)) =
      s.cpu.mem.read32 (blockBase s.cpu.pc + BitVec.ofNat 64 (4 * site.val)) by
        simp only [Memory.read32, Memory.read8, bytes 0 (by decide), bytes 1 (by decide),
          bytes 2 (by decide), bytes 3 (by decide)]).trans word

theorem stack_store_grant {s : Invocation} {offset width : Nat}
    (fit : offset + width ≤ (frameRegion s).size) :
    ∀ i < width, WritableByte s ((frameRegion s).base + BitVec.ofNat 64 offset + BitVec.ofNat 64 i) := by
  intro i within
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact .inl ⟨offset + i, by omega, rfl⟩

theorem MemoryKept.stack_writable {s : Invocation} {memory : Memory} (kept : MemoryKept s memory)
    (entry : Entry s) : Snappy.GetUncompressedLength.ARM64.StackWritable memory (frameRegion s).base := by
  intro i within
  exact (allPerm_eq kept.permissions _ _ _).trans (entry.stackWrite i within)

theorem readable_of_window {m n : Memory} {base : Addr} {width : Nat}
    (permissions : ∀ a, m.perm a = n.perm a)
    (same : ∀ i < width, m.cells (base + BitVec.ofNat 64 i) = n.cells (base + BitVec.ofNat 64 i))
    (readable : n.canRead base width = true) : m.canRead base width = true := by
  have lazy : m.allNoLazyFree base width = n.allNoLazyFree base width := by
    clear readable
    induction width generalizing base with
    | zero => rfl
    | succ width ih =>
      have first : m.cells base = n.cells base := by simpa using same 0 (by omega)
      have rest : ∀ i < width, m.cells (base + 1#64 + BitVec.ofNat 64 i) =
          n.cells (base + 1#64 + BitVec.ofNat 64 i) := by
        intro i within
        simpa only [BitVec.ofNat_add, ← BitVec.add_assoc] using same (1 + i) (by omega)
      simp only [Memory.allNoLazyFree, Memory.isLazyFree, first, ih rest]
  unfold Memory.canRead at *
  rwa [allPerm_eq permissions, lazy]

theorem MemoryKept.borrow_read {s : Invocation} {memory : Memory} (kept : MemoryKept s memory)
    (entry : Entry s) {r : Region} (member : r ∈ borrowed s) (offset width : Nat)
    (fits : offset + width ≤ r.size) (original : s.cpu.mem.canRead (r.base + BitVec.ofNat 64 offset) width = true) :
    memory.canRead (r.base + BitVec.ofNat 64 offset) width = true :=
  readable_of_window kept.permissions (kept.borrow_window entry member offset width fits) original

theorem RegionByte.nested {r : Region} {offset width i : Nat}
    (fits : offset + width ≤ r.size) (inside : i < width) :
    RegionByte r (r.base + BitVec.ofNat 64 offset + BitVec.ofNat 64 i) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact ⟨offset + i, by omega, rfl⟩

theorem CapacityByte.nested {r : Region} {capacity offset width i : Nat}
    (afterHeader : 8 ≤ offset) (fits : offset + width ≤ capacity) (inside : i < width) :
    CapacityByte r capacity (r.base + BitVec.ofNat 64 offset + BitVec.ofNat 64 i) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact ⟨offset + i, by omega, by omega, rfl⟩

theorem Entry.block_not_written {s : Invocation} (entry : Entry s) {address : Addr}
    (writes : WritableByte s address) : Snappy.CompressBlock.ARM64.OutsideCode (blockBase s.cpu.pc) address := by
  intro i j lane equal
  apply entry.borrow_immutable (r := blockRegion s) (by simp [borrowed]) _ writes
  have limits := i.isLt
  exact equal ▸ RegionByte.nested (r := blockRegion s) (offset := 4 * i.val) (width := 4)
    (by unfold blockRegion; dsimp; omega) lane

theorem Entry.wrapper_not_written {s : Invocation} (entry : Entry s) {address : Addr}
    (writes : WritableByte s address) (i : Fin Image.arm64Words.length) {j : Nat}
    (lane : j < 4) :
    s.cpu.pc + BitVec.ofNat 64 (4 * i.val) + BitVec.ofNat 64 j ≠ address := by
  intro equal
  apply entry.borrow_immutable (r := wrapperRegion s) (by simp [borrowed]) _ writes
  have limits := i.isLt
  exact equal ▸ RegionByte.nested (r := wrapperRegion s) (offset := 4 * i.val) (width := 4)
    (by unfold wrapperRegion; dsimp; omega) lane

theorem Entry.stack_code {s : Invocation} (entry : Entry s) :
    StackCodeSeparate s.cpu.pc (frameRegion s).base := by
  intro i j lane offset within
  refine entry.wrapper_not_written (.inl ?_) i lane
  exact ⟨offset, within, rfl⟩

theorem Entry.frame_alignment {s : Invocation} (entry : Entry s) :
    (frameRegion s).base &&& 15#64 = 0#64 := by
  have initial := entry.stackAligned
  change (s.cpu.sp &&& 15#64 == 0#64) = true at initial
  have aligned : s.cpu.sp &&& 15#64 = 0#64 := beq_iff_eq.mp initial
  apply Snappy.GetUncompressedLength.ARM64.mask_aligned
  change (s.cpu.sp - 128#64).toNat % 16 = 0
  rw [BitVec.toNat_sub_of_le entry.frameAboveZero]
  change (s.cpu.sp.toNat - 128) % 16 = 0

  have natural := congrArg BitVec.toNat aligned
  rw [BitVec.toNat_and] at natural
  change s.cpu.sp.toNat &&& (2^4 - 1) = 0 at natural
  rw [Nat.and_two_pow_sub_one_eq_mod] at natural
  omega

end Snappy.Compress.ARM64

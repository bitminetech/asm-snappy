import SnappyProofs.Uncompress.ARM64Invocation

namespace Snappy.Uncompress.ARM64

open Arm64
open Snappy.ReadLength.ARM64 (Region)
open Snappy.GetUncompressedLength.ARM64
  (stackBase stackStores storeStack prelude prelude_stack_stores stored_stack_cells_outside
   stackStores_aligned storeStack_stillReadable storeStack_permissions prelude_placement makeSpan local_span_layout disjointOffsets)
open SnappyProofs.ARM64Memory

def ByteIn (region : Region) (address : Addr) : Prop :=
  ∃ offset < region.size, address = region.base + BitVec.ofNat 64 offset

structure CellsWithin (region : Region) (prior next : Memory) : Prop where
  cells : ∀ address, ¬ ByteIn region address → next.cells address = prior.cells address
  perm : ∀ address, next.perm address = prior.perm address
  readable : ∀ address width, prior.canRead address width = true → next.canRead address width = true

theorem CellsWithin.trans {region : Region} {first middle final : Memory}
    (left : CellsWithin region first middle) (right : CellsWithin region middle final) :
    CellsWithin region first final :=
  ⟨fun addr outsider => (right.cells addr outsider).trans (left.cells addr outsider),
    fun addr => (right.perm addr).trans (left.perm addr),
    fun addr width granted => right.readable addr width (left.readable addr width granted)⟩

theorem CellsWithin.write64 (memory : Memory) (dest value : Addr) (region : Region)
    (granted : ∀ i < 8, ByteIn region (dest + BitVec.ofNat 64 i)) :
    CellsWithin region memory (memory.write64 dest value) := by
  refine ⟨?_, fun addr => write64_perm memory dest addr value,
    fun addr width => write64_keeps_readable memory dest value addr width⟩
  intro addr outside
  apply write64_cells_outside
  intro i valid same
  exact outside (same ▸ granted i valid)

theorem word_in_frame (s : Invocation) (offset : Nat) (fits : offset + 8 ≤ 128) :
    ∀ i < 8, ByteIn (frameRegion s)
      ((frameRegion s).base + BitVec.ofNat 64 offset + BitVec.ofNat 64 i) := by
  intro i hi
  refine ⟨offset + i, by change offset + i < 128; omega, ?_⟩
  rw [BitVec.ofNat_add, BitVec.add_assoc]

theorem prelude_changes {s : Invocation} : CellsWithin (frameRegion s) s.cpu.mem (prelude s.cpu).mem := by
  rw [prelude_stack_stores]
  refine ⟨?_, storeStack_permissions _ _ _, storeStack_stillReadable _ _ _⟩
  intro addr outsider
  apply stored_stack_cells_outside
  intro row member i hi same
  have bounds := stackStores_aligned s.cpu row member
  apply outsider
  refine ⟨row.1 + i, ?_, ?_⟩
  · change row.1 + i < 128
    omega
  · rw [same, BitVec.ofNat_add, BitVec.add_assoc]
    rfl

theorem make_span_changes {s : Invocation} :
    CellsWithin (frameRegion s) (prelude s.cpu).mem (makeSpan (prelude s.cpu)).mem := by
  let state := prelude s.cpu
  let payload := state.readReg64 .x0 + state.mem.read64 (state.readReg64 .x0 + 8#64)
  let count := state.mem.read64 (state.readReg64 .x0 + 16#64)
  let base := (frameRegion s).base
  have stack : state.sp = base := (prelude_placement s.cpu).1
  change CellsWithin (frameRegion s) state.mem
    ((state.mem.write64 (state.sp + 96#64) payload).write64 (state.sp + 104#64) count)
  rw [stack]
  exact (CellsWithin.write64 _ _ _ _ (word_in_frame s 96 (by decide))).trans
    (CellsWithin.write64 _ _ _ _ (word_in_frame s 104 (by decide)))

theorem readerStart_changes {s : Invocation} :
    CellsWithin (frameRegion s) s.cpu.mem (readerStart s).cpu.mem :=
  prelude_changes.trans make_span_changes

theorem CellsWithin.outside_region {r other : Region} {before after : Memory}
    (effect : CellsWithin r before after) (rvalid : r.valid) (ovalid : other.valid)
    (apart : r.disjoint other) {i : Nat} (valid : i < other.size) :
    after.cells (other.base + BitVec.ofNat 64 i) = before.cells (other.base + BitVec.ofNat 64 i) := by
  apply effect.cells
  rintro ⟨offset, within, coincides⟩
  exact disjointOffsets rvalid ovalid apart within valid coincides.symm

theorem CellsWithin.outside_word {r other : Region} {before after : Memory}
    (effect : CellsWithin r before after) (rvalid : r.valid) (ovalid : other.valid)
    (apart : r.disjoint other) {offset : Nat} (fits : offset + 8 ≤ other.size) :
    after.read64 (other.base + BitVec.ofNat 64 offset) =
      before.read64 (other.base + BitVec.ofNat 64 offset) := by
  apply read64_eq_of_cells
  intro i hi
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact effect.outside_region rvalid ovalid apart (by omega)

theorem CellsWithin.canWrite {r : Region} {before after : Memory}
    (effect : CellsWithin r before after) (address : Addr) (width : Nat) :
    after.canWrite address width = before.canWrite address width := allPerm_eq effect.perm _ _ _

theorem CellsWithin.canExec {r : Region} {before after : Memory}
    (effect : CellsWithin r before after) (address : Addr) (width : Nat) :
    after.canExec address width = before.canExec address width := allPerm_eq effect.perm _ _ _

end Snappy.Uncompress.ARM64

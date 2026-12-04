import SnappyProofs.CompressBlock.RISCV64TableClear

noncomputable section

namespace Snappy.CompressBlock.RISCV64

open SnappyProofs.RISCV64Scalar
open Snappy.Compress.RISCV64.Encoder
open Snappy.ReadLength.RISCV64 (Event Access)
open Snappy.UncompressBlock.RISCV64 (Covers OwnsEvents)
open SnappyProofs.ARM64Memory

def clearTrace (start : Call) (index count : Nat) : List Event :=
  (List.range' index count).flatMap (clearEvents start)

def clearedMemory (start : Call) (memory : Memory) (index count : Nat) : Memory :=
  (List.range' index count).foldl (fun current i => current.write64 (tableWord start i) 0#64) memory

theorem clearRange {start : Call} (entry : Entry image start) (c : Cursor start)
    (index rows count : Nat) (remaining : index + (count + 1) = rows) (fits : rows ≤ 4096)
    (pc : c.cpu.pc = start.code + 72#64)
    (pointer : c.cpu.reg 5 = tableWord start index)
    (limit : c.cpu.reg 7 = tableWord start rows) :
    ∃ after : Cursor start, Path image start.code (clearTrace start index (count + 1)) c.machine after.machine ∧
      after.cpu.pc = start.code + 82#64 ∧ after.cpu.reg 5 = tableWord start rows ∧
      (∀ r, r ≠ 5 → after.cpu.reg r = c.cpu.reg r) ∧
      after.memory = clearedMemory start c.memory index (count + 1) := by
  induction count generalizing c index with
  | zero =>
    obtain ⟨done, ran, finalPC, finalPointer, preserved, memory⟩ :=
      clearStep entry c index rows (by omega) fits pc pointer limit
    have finish : index + 1 = rows := by omega
    rw [finish] at finalPC finalPointer
    simp at finalPC
    refine ⟨done, ?_, finalPC, finalPointer, preserved, memory⟩
    simpa [clearTrace, List.range'_succ] using ran
  | succ count ih =>
    obtain ⟨next, step, nextPC, advanced, preserved, memory⟩ :=
      clearStep entry c index rows (by omega) fits pc pointer limit
    have later : index + 1 < rows := by omega
    have atLoop : next.cpu.pc = start.code + 72#64 := by simpa [later] using nextPC
    have nextLimit := (preserved 7 (by decide)).trans limit
    obtain ⟨after, rest, finalPC, finalPointer, restPreserved, finalMemory⟩ :=
      ih next (index + 1) (by omega) atLoop advanced nextLimit
    have executed :
        Path image start.code (clearEvents start index ++ clearTrace start (index + 1) (count + 1))
          c.machine after.machine := Path.append step rest
    refine ⟨after, ?_, finalPC, finalPointer,
      fun r other => (restPreserved r other).trans (preserved r other), ?_⟩
    · change Path image start.code (clearTrace start index (count + 1 + 1)) c.machine after.machine
      unfold clearTrace at executed ⊢
      rw [List.range'_succ, List.flatMap_cons]
      exact executed
    · unfold clearedMemory
      rw [List.range'_succ, List.foldl_cons]
      exact finalMemory.trans (by rw [memory]; rfl)

private theorem fetchKind {a : Addr} (size : Nat) (op : Access)
    (listed : op ∈ Snappy.ReadLength.RISCV64.instructionFetch a size) : op.kind = .fetch := by
  unfold Snappy.ReadLength.RISCV64.instructionFetch at listed
  split at listed
  · obtain rfl := List.mem_singleton.mp listed
    rfl
  · split at listed
    · obtain rfl := List.mem_singleton.mp listed
      rfl
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
      rcases listed with rfl | rfl <;> rfl

theorem clearOwnership (start : Call) (index count : Nat) (past : List Event) :
    OwnsEvents (fun addr => Borrowed start addr 1) past (clearTrace start index count) := by
  apply OwnsEvents.noWritesNeeded
  intro event member op used read i lane
  unfold clearTrace at member
  rcases List.mem_flatMap.mp member with ⟨index, _, seen⟩
  simp only [clearEvents, List.mem_cons, List.not_mem_nil, or_false] at seen
  rcases seen with rfl | rfl | rfl
  all_goals
    unfold Snappy.ReadLength.RISCV64.site at used
    rcases List.mem_append.mp used with fetch | data
    · have kind := fetchKind _ _ fetch
      rw [kind] at read
      contradiction
    · simp only [List.mem_singleton, List.not_mem_nil] at data <;> (subst op; cases read)

/-- The recorded stores initialize all bytes of the selected table before
the search loop may consume any 16-bit entry. -/
theorem clearCoverage (start : Call) (rows offset : Nat) (inside : offset < 8 * rows) :
    Covers (clearTrace start 0 rows) (start.scratch + BitVec.ofNat 64 offset) := by
  let row := offset / 8
  let lane := offset % 8
  let event := Snappy.ReadLength.RISCV64.site start.code 72 4 [⟨.write, tableWord start row, 8⟩]
  let store : Access := ⟨.write, tableWord start row, 8⟩
  have iFits : row < rows := by dsimp [row]; omega
  have laneFits : lane < 8 := Nat.mod_lt _ (by decide)
  have sum : 8 * row + lane = offset := Nat.div_add_mod offset 8
  refine ⟨event, ?_, store, ?_, rfl, lane, laneFits, ?_⟩
  · apply List.mem_flatMap.mpr
    exact ⟨row, List.mem_range'.mpr (by simp; omega), by simp [event, clearEvents]⟩
  · unfold event Snappy.ReadLength.RISCV64.site
    exact List.mem_append_right _ (List.mem_singleton_self _)
  · change start.scratch + BitVec.ofNat 64 offset = tableWord start row + BitVec.ofNat 64 lane
    rw [tableWord, BitVec.add_assoc, BitVec.ofNat_add_ofNat, sum]

end Snappy.CompressBlock.RISCV64

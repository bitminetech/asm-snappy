import SnappyProofs.Compress.ARM64BlockGrant
import SnappyProofs.Compress.ARM64Temporal
import SnappyProofs.Compress.ARM64Reference
import SnappyProofs.CompressBlock.ARM64WrittenBytes
import SnappyProofs.CompressBlock.WriteSpan

namespace Snappy.Compress.ARM64

open Arm64 SnappyProofs.ARM64Memory
open Snappy.GetUncompressedLength.ARM64 (StackSaved StackReadable stackRegisters)
open Snappy.CompressBlock.ARM64
  (CallResult tightOutput outputBudget callSource callCount callOutput callInput Away spanBytes
    spanBytes_append spanBytes_slice spanBytes_eq_of_cells allPerm_bytes allNoLazy_bytes)
open Snappy.ReadLength.ARM64 (Region)

def outputBody (start : Invocation) : Addr := start.place.target.base + 24#64

theorem ChunkGrant.output_address {start : Invocation} {s : State} {consumed count written : Nat}
    (grant : ChunkGrant start s consumed count written) :
    callOutput s = outputBody start + BitVec.ofNat 64 written := by
  rw [grant.output, outputBody, BitVec.ofNat_add, ← BitVec.add_assoc]

theorem result_fits_tight {base : Addr} {s after : State} {elements : ByteArray} {spent : Nat}
    {log : List Snappy.CompressBlock.ARM64.Access} (r : CallResult base s after elements spent log) :
    elements.size ≤ tightOutput (callCount s) := by
  have tight := r.tight
  change elements.size ≤ 3 + callCount s + callCount s / 6
  omega

theorem ChunkGrant.return_kept {start : Invocation} {s after : State} {consumed count written spent : Nat}
    {elements : ByteArray} {log : List Snappy.CompressBlock.ARM64.Access}
    (grant : ChunkGrant start s consumed count written)
    (result : CallResult (blockBase start.cpu.pc) s after elements spent log) :
    MemoryKept start after.mem := by
  apply grant.memory.advance result.runs.permissions
  intro addr outside
  apply result.effects addr
  · intro i inside eq
    apply outside
    refine eq.symm ▸ .inr (.inr (grant.output_part ?_))
    rw [← grant.size]
    exact Nat.lt_of_lt_of_le inside (result_fits_tight result)
  · intro i inside eq
    exact outside (eq.symm ▸ .inr (.inl (grant.scratch_part inside)))
  · intro i inside eq
    exact outside (eq.symm ▸ .inl (grant.cursor_part inside))

theorem ChunkGrant.stack_stays_readable {start : Invocation} {s after : State} {consumed count written spent : Nat}
    {elements : ByteArray} {log : List Snappy.CompressBlock.ARM64.Access}
    (_grant : ChunkGrant start s consumed count written)
    (result : CallResult (blockBase start.cpu.pc) s after elements spent log)
    (readable : StackReadable s.mem (frameRegion start).base) :
    StackReadable after.mem (frameRegion start).base := by
  intro off bounded
  have grant := readable off bounded
  rw [Memory.canRead, Bool.and_eq_true, allNoLazy_bytes] at grant ⊢
  refine ⟨(allPerm_eq result.runs.permissions _ _ _).trans grant.1, ?_⟩
  intro i inside
  exact result.runs.was_written _ (.inr (grant.2 i inside))

theorem ChunkGrant.saved_untouched {start : Invocation} {s after : State} {consumed count written spent : Nat}
    {elements : ByteArray} {log : List Snappy.CompressBlock.ARM64.Access}
    (grant : ChunkGrant start s consumed count written) (entry : Entry start)
    (result : CallResult (blockBase start.cpu.pc) s after elements spent log)
    (saved : StackSaved start.cpu s.mem) : StackSaved start.cpu after.mem := by
  intro index
  rw [← saved index]
  suffices same : ∀ lane < 8, after.mem.cells ((frameRegion start).base + BitVec.ofNat 64 (8 * index.val) + BitVec.ofNat 64 lane) =
      s.mem.cells ((frameRegion start).base + BitVec.ofNat 64 (8 * index.val) + BitVec.ofNat 64 lane) by
    change after.mem.read64 ((frameRegion start).base + BitVec.ofNat 64 (8 * index.val)) =
      s.mem.read64 ((frameRegion start).base + BitVec.ofNat 64 (8 * index.val))
    simp only [Memory.read64, Memory.read8, same 0 (by decide), same 1 (by decide), same 2 (by decide),
      same 3 (by decide), same 4 (by decide), same 5 (by decide), same 6 (by decide), same 7 (by decide)]
  intro lane within
  have used : index.val < 12 := index.isLt
  let address := (frameRegion start).base + BitVec.ofNat 64 (8 * index.val) + BitVec.ofNat 64 lane
  have inFrame : RegionByte (frameRegion start) address :=
    RegionByte.nested (width := 8) (by unfold frameRegion; dsimp; omega) within
  apply result.effects address
  · intro i inside eq
    have fits := result_fits_tight result
    rw [grant.size] at fits
    exact RegionByte.separate entry.frame_valid entry.target_valid (entry.stackSeparate _ (by simp))
      inFrame (eq.symm ▸ CapacityByte.inRegion entry.capacityFits (grant.output_part (by omega)))
  · intro i inside eq
    exact RegionByte.separate entry.frame_valid entry.scratch_valid (entry.stackSeparate _ (by simp))
      inFrame (eq.symm ▸ CapacityByte.inRegion entry.scratchFits (grant.scratch_part inside))
  · intro i inside eq
    rw [grant.cursor, blockCursorSlot, grant.stack] at eq
    have offsets := (BitVec.add_right_inj (frameRegion start).base).mp (by
      simpa only [address, BitVec.add_assoc, ← BitVec.ofNat_add] using eq)
    have natural := congrArg BitVec.toNat offsets
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 8 * index.val + lane < 2^64)] at natural
    change 8 * index.val + lane = (96 + i) % 2^64 at natural
    rw [Nat.mod_eq_of_lt (by omega : 96 + i < 2^64)] at natural
    omega

def inputPrefix (start : Invocation) (consumed : Nat) : ByteArray :=
  (start.place.input.toList.take consumed).toByteArray

def inputSlice (start : Invocation) (consumed count : Nat) : ByteArray :=
  ((start.place.input.toList.drop consumed).take count).toByteArray

theorem inputPrefix_extend (start : Invocation) (consumed count : Nat) :
    inputPrefix start consumed ++ inputSlice start consumed count = inputPrefix start (consumed + count) := by
  apply ByteArray.ext
  apply Array.toList_inj.mp
  simp [inputPrefix, inputSlice, ByteArray.data_append, List.take_add]

theorem ChunkGrant.input_slice {start : Invocation} {s : State} {consumed count written : Nat}
    (grant : ChunkGrant start s consumed count written) (entry : Entry start) :
    callInput s = inputSlice start consumed count := by
  have same : spanBytes s.mem (start.place.source.base + BitVec.ofNat 64 consumed) count =
      spanBytes start.cpu.mem (start.place.source.base + BitVec.ofNat 64 consumed) count :=
    spanBytes_eq_of_cells
      (grant.memory.borrow_window entry (r := start.place.source) (by simp [borrowed]) consumed count
        (Nat.le_trans grant.sourceFits entry.inputFits))
  have window := spanBytes_slice start.cpu.mem start.place.source.base (lo := consumed)
    (hi := consumed + count) (by omega) grant.sourceFits
  rw [Nat.add_sub_cancel_left] at window
  unfold callInput inputSlice
  rw [grant.geometry, grant.size, same, ← entry.sourceData, window]

theorem ChunkGrant.output_extended {start : Invocation} {s after : State} {consumed count spent : Nat}
    {prefixBytes : List UInt8} {elements : ByteArray} {log : List Snappy.CompressBlock.ARM64.Access}
    (grant : ChunkGrant start s consumed count prefixBytes.length) (entry : Entry start)
    (result : CallResult (blockBase start.cpu.pc) s after elements spent log)
    (prior : spanBytes s.mem (outputBody start) prefixBytes.length = prefixBytes) :
    spanBytes after.mem (outputBody start) (prefixBytes ++ elements.toList).length =
      prefixBytes ++ elements.toList := by
  have elemSize : elements.toList.length = elements.size := by
    simp [EthLib.Base.toList_eq_data_toList]
  have total := result_fits_tight result
  rw [grant.size] at total
  have top := entry.target_valid
  unfold Region.valid at top
  have enough := grant.outputFits
  have cap := entry.capacityFits
  have priorPreserved : spanBytes after.mem (outputBody start) prefixBytes.length =
      spanBytes s.mem (outputBody start) prefixBytes.length := by
    apply spanBytes_eq_of_cells
    intro i inside
    let address := outputBody start + BitVec.ofNat 64 i
    have previous : RegionByte start.place.target address := by
      apply CapacityByte.inRegion cap
      exact CapacityByte.nested (offset := 24) (width := prefixBytes.length) (by decide) (by omega) inside
    apply result.effects address
    · intro j width eq
      rw [grant.output_address, BitVec.add_assoc, ← BitVec.ofNat_add] at eq
      have offsets := (BitVec.add_right_inj (outputBody start)).mp eq
      have natural := congrArg BitVec.toNat offsets
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : prefixBytes.length + j < 2 ^ 64)] at natural
      omega
    · intro j width eq
      exact RegionByte.separate entry.scratch_valid entry.target_valid (entry.scratchSeparate _ (by simp))
        (eq ▸ CapacityByte.inRegion entry.scratchFits (grant.scratch_part width)) previous
    · intro j width eq
      exact RegionByte.separate entry.frame_valid entry.target_valid (entry.stackSeparate _ (by simp))
        (eq ▸ grant.cursor_part width) previous
  rw [List.length_append, spanBytes_append, priorPreserved, prior, elemSize, ← grant.output_address, result.output]

end Snappy.Compress.ARM64

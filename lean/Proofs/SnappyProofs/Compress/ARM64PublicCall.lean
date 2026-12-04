import SnappyProofs.Compress.ARM64BlockReturn
import SnappyProofs.CompressBlock.ARM64PublicTrace
import SnappyProofs.CompressBlock.ARM64LiteralBytes

namespace Snappy.Compress.ARM64

open Arm64
open Snappy.CompressBlock.ARM64 (InExtent CallResult PublicCallAgree ScratchIsolation
  publicRead scratchByte callInput callSource callCount callOutput spanBytes read64_extract tight_public_outcome)

structure PublicEq (left right : Invocation) : Prop where
  place : left.place = right.place
  pc : left.cpu.pc = right.cpu.pc
  sp : left.cpu.sp = right.cpu.sp
  link : left.cpu.readReg64 .lr = right.cpu.readReg64 .lr

theorem PublicEq.frame {left right : Invocation} (same : PublicEq left right) :
    (frameRegion left).base = (frameRegion right).base :=
  congrArg (· - 128#64) same.sp

theorem ChunkGrant.descriptor_region {start : Invocation} {s : State} {consumed count used : Nat}
    (grant : ChunkGrant start s consumed count used) {a : Addr}
    (descriptor : InExtent (s.readReg64 .x0) 8 a ∨ InExtent (s.readReg64 .x0 + 8#64) 8 a) :
    RegionByte (frameRegion start) a := by
  have slot : s.readReg64 .x0 = (frameRegion start).base + 104#64 := by rw [grant.descriptor, spanAt, grant.stack]
  rcases descriptor with ⟨i, hi, eq⟩ | ⟨i, hi, eq⟩
  · rw [slot] at eq
    exact eq.symm ▸ RegionByte.nested (offset := 104) (width := 8) (by change 104 + 8 ≤ 128; decide) hi
  · rw [slot, BitVec.add_assoc (frameRegion start).base 104#64 8#64, show 104#64 + 8#64 = 112#64 by rfl] at eq
    exact eq.symm ▸ RegionByte.nested (offset := 112) (width := 8) (by change 112 + 8 ≤ 128; decide) hi

theorem ChunkGrant.public_region {start : Invocation} {s : State} {consumed count used : Nat}
    (grant : ChunkGrant start s consumed count used) (entry : Entry start) {a : Addr} (shared : publicRead s a) :
    RegionByte (frameRegion start) a ∨ RegionByte start.place.source a := by
  rcases shared with descriptor | count | ⟨i, fit, addr⟩ | ⟨i, fit, addr⟩
  · exact .inl (grant.descriptor_region (.inl descriptor))
  · exact .inl (grant.descriptor_region (.inr count))
  · exact .inl (addr.symm ▸ grant.cursor_part fit)
  · rw [grant.size] at fit
    exact .inr (addr.symm ▸ grant.source_part entry fit)

theorem ChunkGrant.separation {start : Invocation} {s : State} {consumed count used : Nat}
    (grant : ChunkGrant start s consumed count used) (entry : Entry start) :
    ScratchIsolation (blockBase start.cpu.pc) s 3 := by
  constructor
  · intro a shared ⟨i, fits, addr⟩
    have table := addr.symm ▸ CapacityByte.inRegion entry.scratchFits (grant.scratch_part fits)
    rcases grant.public_region entry shared with frame | source
    · exact RegionByte.separate entry.frame_valid entry.scratch_valid (entry.stackSeparate _ (by simp)) frame table
    · exact RegionByte.separate entry.scratch_valid (entry.borrowed_valid _ (by simp [borrowed]))
        (entry.scratchSeparate _ (by simp [borrowed])) table source
  · intro a shared ⟨i, fits, addr⟩
    change i < Snappy.CompressBlock.ARM64.tightOutput (callCount s) at fits
    rw [grant.size] at fits
    have target := addr.symm ▸ CapacityByte.inRegion entry.capacityFits (grant.output_part fits)
    rcases grant.public_region entry shared with frame | source
    · exact RegionByte.separate entry.frame_valid entry.target_valid (entry.stackSeparate _ (by simp)) frame target
    · exact RegionByte.separate entry.target_valid (entry.borrowed_valid _ (by simp [borrowed]))
        (entry.outputSeparate _ (by simp [borrowed])) target source

theorem ChunkGrant.agree {left right : Invocation} (same : PublicEq left right) {s t : State}
    {consumed count written : Nat}
    (leftEntry : Entry left) (rightEntry : Entry right)
    (a : ChunkGrant left s consumed count written) (b : ChunkGrant right t consumed count written) :
    PublicCallAgree s t := by
  have span : s.readReg64 .x0 = t.readReg64 .x0 := by
    rw [a.descriptor, b.descriptor]
    change s.sp + 104#64 = t.sp + 104#64
    rw [a.stack, b.stack, same.frame]
  have cursor : s.readReg64 .x2 = t.readReg64 .x2 := by
    rw [a.cursor, b.cursor]
    change s.sp + 96#64 = t.sp + 96#64
    rw [a.stack, b.stack, same.frame]
  have source : callSource s = callSource t := by rw [a.geometry, b.geometry, same.place]
  have size : callCount s = callCount t := a.size.trans b.size.symm
  have output : callOutput s = callOutput t := by rw [a.output, b.output, same.place]
  have alike : (callInput s).toList = (callInput t).toList := by
    rw [a.input_slice leftEntry, b.input_slice rightEntry, inputSlice, inputSlice, same.place]
  have input : spanBytes s.mem (callSource s) (callCount s) = spanBytes t.mem (callSource s) (callCount s) := by
    unfold callInput at alike
    rw [source, size]
    simpa [EthLib.Base.toList_eq_data_toList, source, size] using alike
  have word (addr : Addr) (i : Nat) (fits : i < 8) (eq : s.mem.read64 addr = t.mem.read64 addr) :
      s.mem.read8 (addr + BitVec.ofNat 64 i) = t.mem.read8 (addr + BitVec.ofNat 64 i) := by
    rw [← read64_extract _ _ _ fits, ← read64_extract _ _ _ fits, eq]
  refine ⟨⟨span, by rw [a.table, b.table, same.place], cursor, source, size, output, ?_⟩,
    by rw [a.link, b.link, same.pc]⟩
  intro addr shared
  rcases shared with ⟨i, within, rfl⟩ | ⟨i, within, rfl⟩ | ⟨i, within, rfl⟩ | ⟨i, within, rfl⟩
  · exact word _ i within (show callSource s = t.mem.read64 (s.readReg64 .x0) by rwa [span])
  · apply word _ i within
    rw [span]
    apply BitVec.eq_of_toNat_eq
    unfold callCount at size
    rwa [span] at size
  · exact word _ i within (show callOutput s = t.mem.read64 (s.readReg64 .x2) by rwa [cursor])
  · have equal := congrArg (fun xs : List UInt8 => xs[i]?) input
    simp only [spanBytes, List.getElem?_ofFn, dite_eq_left within, Option.some.injEq] at equal
    exact congrArg UInt8.toBitVec equal

theorem ChunkGrant.public_result {left right : Invocation} (same : PublicEq left right) {s t l r : State}
    {consumed count written na nb : Nat} {leftBytes rightBytes : ByteArray}
    {ta tb : List Snappy.CompressBlock.ARM64.Access}
    (leftEntry : Entry left) (rightEntry : Entry right)
    (a : ChunkGrant left s consumed count written) (b : ChunkGrant right t consumed count written)
    (leftResult : CallResult (blockBase left.cpu.pc) s l leftBytes na ta)
    (rightResult : CallResult (blockBase right.cpu.pc) t r rightBytes nb tb) :
    na = nb ∧ ta = tb ∧ leftBytes.toList = rightBytes.toList := by
  have rightSpec := b.entry rightEntry
  have rightRun := rightResult.runs
  rw [← same.pc] at rightSpec rightRun
  obtain ⟨steps, trace, _, length, limited, lo, hi, bytes⟩ :=
    tight_public_outcome (a.entry leftEntry) rightSpec (a.separation leftEntry)
      (a.agree same leftEntry rightEntry b) leftResult.runs rightRun
  have n : callCount s ≤ 65536 := (a.entry leftEntry).count
  have m : callCount t ≤ 65536 := (b.entry rightEntry).count
  have leftSize := leftResult.tight
  have rightSize := rightResult.tight
  unfold SnappyReference.blockBound at limited
  have leftEq := congrArg BitVec.toNat ((BitVec.add_right_inj (callOutput s)).mp (leftResult.cursor.symm.trans lo))
  have rightEq := congrArg BitVec.toNat ((BitVec.add_right_inj (callOutput t)).mp (rightResult.cursor.symm.trans hi))
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : length < 2^64),
    Nat.mod_eq_of_lt (by omega : leftBytes.size < 2^64)] at leftEq
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : length < 2^64),
    Nat.mod_eq_of_lt (by omega : rightBytes.size < 2^64)] at rightEq
  refine ⟨steps, trace, ?_⟩
  calc
    leftBytes.toList = spanBytes l.mem (callOutput s) leftBytes.size := leftResult.output.symm
    _ = spanBytes l.mem (callOutput s) length := congrArg _ leftEq
    _ = spanBytes r.mem (callOutput t) length := bytes
    _ = spanBytes r.mem (callOutput t) rightBytes.size := congrArg _ rightEq.symm
    _ = rightBytes.toList := rightResult.output

end Snappy.Compress.ARM64

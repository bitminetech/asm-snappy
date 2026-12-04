import SnappyProofs.FrameCompress.ARM64OutputGate
import SnappyProofs.FrameCompress.ARM64Stack
import SnappyProofs.GetUncompressedLength.ARM64Invocation

namespace Snappy.FrameCompress.ARM64

open Arm64 SnappyProofs.ARM64Memory
open Snappy.ReadLength.ARM64 (Region)
open Snappy.GetUncompressedLength.ARM64
  (prelude stackBase prelude_placement prelude_stack_stores stored_stack_cells_outside stackStores_aligned
    storeStack_stillReadable prelude_saved StackSaved disjointOffsets)

private theorem SupportedExtent.valid {r : Region} (mapped : SupportedExtent r) : r.valid := by
  unfold Region.valid
  unfold SupportedExtent at mapped
  omega

theorem Entry.prelude_cell {s : Invocation} (entry : Entry s) (r : Region)
    (region : r ∈ borrowed s.place ++ [s.place.scratch, s.place.target]) {i : Nat} (fits : i < r.size) :
    (prelude s.cpu).mem.cells (r.base + BitVec.ofNat 64 i) = s.cpu.mem.cells (r.base + BitVec.ofNat 64 i) := by
  have stackMapped := (entry.mapped (frameRegion s) (by simp)).valid
  have mapped := (entry.mapped r (List.mem_append.mpr (by
    rcases List.mem_append.mp region with borrowed | own
    · exact Or.inl borrowed
    · rcases (show r = s.place.scratch ∨ r = s.place.target by simpa using own) with rfl | rfl
      · exact Or.inr (by simp)
      · exact Or.inr (by simp)))).valid
  rw [prelude_stack_stores]
  apply stored_stack_cells_outside
  intro row member lane inside
  obtain ⟨room, divisor⟩ := stackStores_aligned s.cpu row member
  have stackSlot : row.1 + lane < (frameRegion s).size := by
    change row.1 + lane < 128
    omega
  have apart := disjointOffsets stackMapped mapped (entry.stackSeparate r region)
    (i := row.1 + lane) (j := i) stackSlot fits
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact Ne.symm apart

theorem Entry.prelude_word {s : Invocation} (entry : Entry s) (r : Region)
    (region : r ∈ borrowed s.place ++ [s.place.scratch, s.place.target]) {i : Nat} (fits : i + 8 ≤ r.size) :
    (prelude s.cpu).mem.read64 (r.base + BitVec.ofNat 64 i) = s.cpu.mem.read64 (r.base + BitVec.ofNat 64 i) := by
  apply read64_eq_of_cells
  intro lane inside
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact entry.prelude_cell r region (by omega)

theorem prelude_read {s : State} {address : Addr} {size : Nat}
    (readable : s.mem.canRead address size = true) : (prelude s).mem.canRead address size = true := by
  rw [prelude_stack_stores]
  exact storeStack_stillReadable _ _ _ _ _ readable

def rejected (place : Placement) : Prop :=
  place.scratchCapacity < scratchBytes ∨ place.outputCapacity < 24 + SnappyReference.frameBound place.input.size

instance (place : Placement) : Decidable (rejected place) := by
  unfold rejected
  infer_instance

structure PrefixResult (initial : Invocation) (finish : State) : Prop where
  pc : finish.pc = (if rejected initial.place then smallBufferLabel initial.place.code else initial.place.code + 108#64)
  memory : finish.mem = (prelude initial.cpu).mem
  input : finish.readReg64 .x19 = initial.place.source.base
  size : (finish.readReg64 .x20).toNat = initial.place.input.size
  scratch : finish.readReg64 .x21 = initial.place.scratch.base
  target : finish.readReg64 .x22 = initial.place.target.base
  sp : finish.sp = stackFloor initial.cpu
  live : finish.status = .Running
  image : Loaded initial.place.code finish.mem
  saved : StackSaved initial.cpu finish.mem

def Schedule.prefix (s : Invocation) : List Snappy.UncompressBlock.ARM64.Access :=
  prologue s.place.code (stackFloor s.cpu) ++ input s.place.code s.place.sourceHeader ++
    scratch s.place.code s.place.scratch.base ++
    if s.place.scratchCapacity < scratchBytes then []
    else output s.place.code s.place.target.base (decide (s.place.outputCapacity < 24))

set_option maxHeartbeats 5000000 in
theorem replay_prefix_observed {s : Invocation} (entry : Entry s) :
    ∃ finish count, LocalPath s.place.code count (Schedule.prefix s) s.cpu finish ∧
      count ≤ 27 ∧ PrefixResult s finish := by
  classical
  let saved := prelude s.cpu
  obtain ⟨pushed, code⟩ := replay_prologue_observed entry
  obtain ⟨sp, savePC, live, arg0, arg1⟩ := prelude_placement s.cpu
  have arg2 : saved.readReg64 .x2 = s.cpu.readReg64 .x2 := rfl
  have savedPC : saved.pc = s.place.code + 28#64 := savePC.trans (congrArg (· + 28#64) entry.pc)
  have first : saved.mem.canRead (saved.readReg64 .x0 + 8#64) 8 = true := by
    rw [show saved.readReg64 .x0 = s.place.sourceHeader from arg0.trans entry.inputArgument]
    exact prelude_read entry.offsetReadable
  have second : saved.mem.canRead (saved.readReg64 .x0 + 16#64) 8 = true := by
    rw [show saved.readReg64 .x0 = s.place.sourceHeader from arg0.trans entry.inputArgument]
    exact prelude_read entry.countReadable
  obtain ⟨args, _, loaded, source, atScratch, inputTrace⟩ := replay_input_observed code (live.trans entry.running) savedPC first second
  have header (offset : Nat) (fits : offset + 8 ≤ 24) :
      saved.mem.read64 (s.place.sourceHeader + BitVec.ofNat 64 offset) =
        s.cpu.mem.read64 (s.place.sourceHeader + BitVec.ofNat 64 offset) :=
    entry.prelude_word (inputHeader s.place) (by simp [borrowed]) fits
  have arg : saved.readReg64 .x0 = s.place.sourceHeader := arg0.trans entry.inputArgument
  have pointer : args.readReg64 .x19 = s.place.source.base := by
    rw [source.source, arg, header 8 (by decide)]
    exact entry.sourcePointer
  have size : (args.readReg64 .x20).toNat = s.place.input.size := by
    rw [source.length, arg, header 16 (by decide)]
    exact entry.sourceCount
  have scratch : args.readReg64 .x21 = s.place.scratch.base := source.scratch.trans (arg1.trans entry.scratchArgument)
  have target : args.readReg64 .x22 = s.place.target.base := source.target.trans (arg2.trans entry.targetArgument)
  have scratchRead : args.mem.canRead (args.readReg64 .x21) 8 = true := by
    rw [source.memory, scratch]
    exact prelude_read entry.scratchHeader
  obtain ⟨work, _, checked, workMem, workLive, workSp, workPc, workReg, scratchTrace⟩ :=
    replay_scratch_gate_observed (source.memory ▸ code) (source.live.trans (live.trans entry.running)) atScratch scratchRead
  have scratchWord : (args.mem.read64 (args.readReg64 .x21)).toNat = s.place.scratchCapacity := by
    rw [source.memory, scratch]
    have h := entry.prelude_word s.place.scratch (by simp) (i := 0) entry.scratchHeaderSpace
    change saved.mem.read64 (s.place.scratch.base + 0#64) = s.cpu.mem.read64 (s.place.scratch.base + 0#64) at h
    rw [BitVec.add_zero] at h
    rw [h]
    exact entry.scratchCount
  have workMemory : work.mem = saved.mem := workMem.trans source.memory
  have workPointer : work.readReg64 .x19 = s.place.source.base := (workReg 19 (by decide) (by decide)).trans pointer
  have workCount : (work.readReg64 .x20).toNat = s.place.input.size :=
    (congrArg BitVec.toNat (workReg 20 (by decide) (by decide))).trans size
  have workScratch : work.readReg64 .x21 = s.place.scratch.base := (workReg 21 (by decide) (by decide)).trans scratch
  have workTarget : work.readReg64 .x22 = s.place.target.base := (workReg 22 (by decide) (by decide)).trans target
  have workStack : work.sp = stackFloor s.cpu := workSp.trans (source.sp.trans sp)
  have imageWork : Loaded s.place.code work.mem := workMemory ▸ code
  have kept : StackSaved s.cpu work.mem := workMemory ▸ prelude_saved s.cpu
  have traced := (pushed.append loaded).append checked
  rw [inputTrace, arg, scratchTrace, scratch] at traced
  by_cases insufficient : s.place.scratchCapacity < scratchBytes
  · have targetPc : work.pc = smallBufferLabel s.place.code := by simpa only [scratchWord, insufficient, ite_true] using workPc
    refine ⟨work, 17, ?_, by decide, ⟨?_, workMemory, workPointer,
      workCount, workScratch, workTarget, workStack, workLive, imageWork, kept⟩⟩
    · simpa [Schedule.prefix, insufficient, stackFloor, stackBase] using traced
    · simp [rejected, insufficient, targetPc]
  · have targetPc : work.pc = s.place.code + 68#64 := by simpa only [scratchWord, insufficient, ite_false] using workPc
    have outputRead : work.mem.canRead (work.readReg64 .x22) 8 = true := by
      rw [workTarget, workMemory]
      exact prelude_read entry.targetHeader
    obtain ⟨finish, _, count, output, bound, finalLive, finalMem, finalSp, finalPc, finalReg, outputTrace⟩ :=
      replay_output_gate_observed imageWork workLive targetPc outputRead
    have finalMemory : finish.mem = saved.mem := finalMem.trans workMemory
    have outputWord : (work.mem.read64 (work.readReg64 .x22)).toNat = s.place.outputCapacity := by
      rw [workMemory, workTarget]
      have h := entry.prelude_word s.place.target (by simp) (i := 0) entry.targetHeaderSpace
      change saved.mem.read64 (s.place.target.base + 0#64) = s.cpu.mem.read64 (s.place.target.base + 0#64) at h
      rw [BitVec.add_zero] at h
      rw [h]
      exact entry.targetCount
    have boundWord : (limitWord (work.readReg64 .x20)).toNat = SnappyReference.frameBound s.place.input.size := by
      have h : work.readReg64 .x20 = BitVec.ofNat 64 s.place.input.size := by
        apply BitVec.eq_of_toNat_eq
        rw [workCount, BitVec.toNat_ofNat]
        exact (Nat.mod_eq_of_lt (by have := entry.input_size; omega)).symm
      rw [h, entry.frame_bound, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (frame_bound_fits entry.input_size)]
    refine ⟨finish, 17 + count, ?_, by omega,
      ⟨?_, finalMemory, (finalReg 19 (by decide) (by decide)).trans workPointer,
        (congrArg BitVec.toNat (finalReg 20 (by decide) (by decide))).trans workCount,
        (finalReg 21 (by decide) (by decide)).trans workScratch,
        (finalReg 22 (by decide) (by decide)).trans workTarget, finalSp.trans workStack,
        finalLive, finalMemory ▸ code, finalMemory ▸ prelude_saved s.cpu⟩⟩
    · rw [outputTrace, workTarget] at output
      have value := outputWord
      rw [workTarget] at value
      rw [value] at output
      simpa [Schedule.prefix, insufficient, stackFloor, stackBase] using traced.append output
    · simpa only [rejected, insufficient, false_or, outputWord, boundWord] using finalPc

theorem replay_prefix {s : Invocation} (entry : Entry s) :
    ∃ finish count trace, LocalPath s.place.code count trace s.cpu finish ∧ count ≤ 27 ∧ PrefixResult s finish := by
  obtain ⟨finish, count, path, limit, fields⟩ := replay_prefix_observed entry
  exact ⟨finish, count, _, path, limit, fields⟩

end Snappy.FrameCompress.ARM64

import SnappyProofs.FrameCompress.ARM64Identifier
import SnappyProofs.FrameCompress.ARM64Prefix
import SnappyProofs.FrameCompress.ARM64Stores

namespace Snappy.FrameCompress.ARM64

open Arm64 SnappyProofs.ARM64Memory
open Snappy.ReadLength.ARM64 (Region)
open Snappy.GetUncompressedLength.ARM64 (prelude prelude_stack_stores storeStack_permissions disjointOffsets)

/-- The initial stream write is a packed eight-byte prefix followed by the two remaining bytes. -/
def identifierMemory (s : Invocation) : Memory :=
  ((prelude s.cpu).mem.write64 (s.place.target.base + 24#64) 0x50614e73000006ff#64).writeSized
    .H16 (s.place.target.base + 32#64) 0x5970#64

theorem Entry.region_valid {s : Invocation} (entry : Entry s) (r : Region)
    (member : r ∈ borrowed s.place ++ [s.place.scratch, s.place.target, frameRegion s]) : r.valid := by
  have mapped := entry.mapped r member
  unfold Region.valid
  unfold SupportedExtent at mapped
  omega

theorem Entry.output_code {s : Invocation} (entry : Entry s) (site : Fin Image.arm64Words.length)
    {lane offset : Nat} (laneFits : lane < 4) (offsetFits : offset < s.place.target.size) :
    s.place.code + BitVec.ofNat 64 (4 * site.val) + BitVec.ofNat 64 lane ≠
      s.place.target.base + BitVec.ofNat 64 offset := by
  have code := entry.region_valid (wrapperRegion s.place) (by simp [borrowed, executable])
  have target := entry.region_valid s.place.target (by simp)
  have apart := entry.targetSeparate (wrapperRegion s.place) (by simp [borrowed, executable])
  have atSite : 4 * site.val + lane < (wrapperRegion s.place).size := by
    have known : site.val < 120 := site.isLt
    change 4 * site.val + lane < 480
    omega
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact Ne.symm (disjointOffsets target code apart offsetFits atSite)

theorem Entry.frame_output {s : Invocation} (entry : Entry s) {localOffset offset : Nat}
    (localFits : localOffset < 128) (offsetFits : offset < s.place.target.size) :
    stackFloor s.cpu + BitVec.ofNat 64 localOffset ≠ s.place.target.base + BitVec.ofNat 64 offset := by
  exact disjointOffsets (entry.region_valid (frameRegion s) (by simp))
    (entry.region_valid s.place.target (by simp)) (entry.stackSeparate s.place.target (by simp))
    localFits offsetFits

structure Starter (initial : Invocation) (finish : State) : Prop where
  pc : finish.pc = initial.place.code + 152#64
  mem : finish.mem = identifierMemory initial
  input : finish.readReg64 .x19 = initial.place.source.base
  size : (finish.readReg64 .x20).toNat = initial.place.input.size
  scratch : finish.readReg64 .x21 = initial.place.scratch.base
  target : finish.readReg64 .x22 = initial.place.target.base
  pos : finish.readReg64 .x23 = 0
  out : finish.readReg64 .x24 = initial.place.target.base + 34#64
  compressed : finish.readReg64 .x26 = initial.place.scratch.base + 32776#64
  sp : finish.sp = stackFloor initial.cpu
  live : finish.status = .Running
  code : Loaded initial.place.code finish.mem

theorem replay_starter_observed {s : Invocation} (entry : Entry s) (enough : ¬rejected s.place) :
    ∃ finish count, LocalPath s.place.code count
      (Schedule.prefix s ++ Schedule.identifier s.place.code (s.place.target.base + 24#64)) s.cpu finish ∧ count ≤ 38 ∧ Starter s finish := by
  obtain ⟨body, ticks, entered, bound, start⟩ := replay_prefix_observed entry
  have atBody : body.pc = s.place.code + 108#64 := by simpa only [enough, ite_false] using start.pc
  have capacity : 34 ≤ s.place.outputCapacity := by
    have large : 24 + SnappyReference.frameBound s.place.input.size ≤ s.place.outputCapacity := by
      exact Nat.le_of_not_gt (fun small => enough (Or.inr small))
    change 24 + (10 + s.place.input.size + 8 * SnappyReference.frameDataChunkCount s.place.input.size) ≤
      s.place.outputCapacity at large
    omega
  have writable : body.mem.canWrite s.place.target.base s.place.outputCapacity = true := by
    rw [start.memory, prelude_stack_stores]
    rw [Snappy.GetUncompressedLength.ARM64.storeStack_canWrite]
    exact entry.outputWrite
  have wordWrite : body.mem.canWrite (body.readReg64 .x22 + 24#64) 8 = true := by
    rw [start.target]
    exact canWrite_slice writable 24 8 (by omega)
  let written := body.mem.write64 (body.readReg64 .x22 + 24#64) 0x50614e73000006ff#64
  have tailWrite : written.canWrite (body.readReg64 .x22 + 24#64 + 8#64) 2 = true := by
    rw [write64_canWrite, start.target, BitVec.add_assoc]
    exact canWrite_slice writable 32 2 (by omega)
  have capacityFits := entry.capacityFits
  have wordLoaded : Loaded s.place.code written := by
    apply start.image.write64
    intro site lane laneFits i within
    rw [start.target]
    change _ ≠ s.place.target.base + BitVec.ofNat 64 24 + BitVec.ofNat 64 i
    rw [BitVec.add_assoc s.place.target.base, ← BitVec.ofNat_add]
    exact entry.output_code site (offset := 24 + i) laneFits (by omega)
  have tailLoaded : Loaded s.place.code (written.writeSized .H16 (body.readReg64 .x22 + 24#64 + 8#64) 0x5970#64) := by
    apply wordLoaded.writeSized
    intro site lane laneFits i within
    change i < 2 at within
    rw [start.target]
    rw [BitVec.add_assoc s.place.target.base 24#64 8#64]

    change _ ≠ s.place.target.base + BitVec.ofNat 64 32 + BitVec.ofNat 64 i
    rw [BitVec.add_assoc s.place.target.base, ← BitVec.ofNat_add]
    exact entry.output_code site (offset := 32 + i) laneFits (by omega)
  obtain ⟨finish, identified, result⟩ :=
    replay_identifier_observed start.image start.live atBody wordWrite tailWrite wordLoaded tailLoaded
  have memory : finish.mem = identifierMemory s := by
    have code := result.mem
    change finish.mem = (body.mem.write64 (body.readReg64 .x22 + 24#64) 0x50614e73000006ff#64).writeSized
      .H16 (body.readReg64 .x22 + 24#64 + 8#64) 0x5970#64 at code
    rw [code, start.memory, start.target, BitVec.add_assoc]
    rfl
  have out : finish.readReg64 .x24 = s.place.target.base + 34#64 := by
    have ptr := result.output
    change finish.readReg64 .x24 = body.readReg64 .x22 + 24#64 + 10#64 at ptr
    simpa [start.target, BitVec.add_assoc] using ptr
  have path := entered.append identified
  change LocalPath s.place.code (ticks + 11)
    (Schedule.prefix s ++ Schedule.identifier s.place.code (body.readReg64 .x22 + 24#64)) s.cpu finish at path
  rw [start.target] at path
  exact ⟨finish, ticks + 11, path, by omega, ⟨result.pc, memory,
    (result.registers 19 (by decide) (by decide) (by decide) (by decide)).trans start.input,
    (congrArg BitVec.toNat (result.registers 20 (by decide) (by decide) (by decide) (by decide))).trans start.size,
    (result.registers 21 (by decide) (by decide) (by decide) (by decide)).trans start.scratch,
    (result.registers 22 (by decide) (by decide) (by decide) (by decide)).trans start.target,
    result.position, out, by rw [result.scratch, start.scratch], result.stack.trans start.sp,
    result.live.trans start.live, result.loaded⟩⟩

theorem replay_starter {s : Invocation} (entry : Entry s) (enough : ¬rejected s.place) :
    ∃ finish count trace, LocalPath s.place.code count trace s.cpu finish ∧ count ≤ 38 ∧ Starter s finish := by
  obtain ⟨finish, count, path, limit, facts⟩ := replay_starter_observed entry enough
  exact ⟨finish, count, _, path, limit, facts⟩

end Snappy.FrameCompress.ARM64

import SnappyProofs.FrameCompress.ARM64EmitGrants

namespace Snappy.FrameCompress.ARM64

open Arm64 SnappyProofs.ARM64Memory
open Snappy.UncompressBlock.ARM64 (Access)

def emittedBytes (raw : Bool) (data payload : List UInt8) : List UInt8 :=
  chunkHeader raw payload.length ++ Snappy.FrameCompress.checksumBytes data ++ payload

theorem emittedBytes_eq (raw : Bool) (data payload : List UInt8) :
    emittedBytes raw data payload =
      Snappy.FrameCompress.wrapChunk (if raw then EthLib.Networking.Snappy.uncompressedType
        else EthLib.Networking.Snappy.compressedType) (Snappy.FrameCompress.checksumBytes data ++ payload) := by
  simp [emittedBytes, Snappy.FrameCompress.wrapChunk, chunkHeader, List.append_assoc, Nat.add_comm]

private theorem digest_stored (memory : Memory) (address word digest : Addr) (i : Nat) (within : i < 4) :
    ((memory.writeSized .W32 address word).writeSized .W32 (address + 4#64) digest).read8
      (address + BitVec.ofNat 64 (4 + i)) = digest.extractLsb' (8 * i) 8 := by
  rw [BitVec.ofNat_add, ← BitVec.add_assoc]
  exact wordStore_byte _ _ _ i within

private theorem chunk_stores_outside (raw : Bool) (cpu : State) (address : Addr)
    (apart : ∀ i < 8, address ≠ cpu.readReg64 .x24 + BitVec.ofNat 64 i) :
    (chunkStores cpu raw).cells address = cpu.mem.cells address := by
  unfold chunkStores
  rw [sized_outside _ .W32 _ _ _, sized_outside _ .W32 _ _ _]
  · intro i lane
    exact apart i (by change i < 4 at lane; omega)
  · intro i lane
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact apart (4 + i) (by change i < 4 at lane; omega)

private theorem chunk_stores_perm (raw : Bool) (cpu : State) (a : Addr) :
    (chunkStores cpu raw).perm a = cpu.mem.perm a := by
  unfold chunkStores
  rw [sized_permissions, sized_permissions]

private theorem copy_grants {s : Invocation} {cpu copy : State} {raw : Bool} {src dst : Nat} {payload : List UInt8}
    (entry : Entry s) (info : OutputChunkReady s cpu raw src dst payload)
    (prepared : OutputCopyReady s cpu copy raw src dst payload) :
    CopyGrants s.place.code copy := by
  have sourceFits := info.sourceFits
  have targetFits := info.targetFits
  have cap := entry.capacityFits
  have eachReadable (i : Nat) (within : i < payload.length) :
      copy.mem.canRead (sourceChunkAt cpu raw + BitVec.ofNat 64 i) 1 = true := by
    apply readable_of_window (fun a => prepared.mem ▸ chunk_stores_perm raw cpu a)
    · intro lane inside
      obtain rfl : lane = 0 := by omega
      simp only [BitVec.add_zero]
      rw [prepared.mem]
      apply chunk_stores_outside
      intro j hj
      rw [info.origin, BitVec.add_assoc, ← BitVec.ofNat_add, info.output, targetOffset_add]
      exact entry.copy_separate raw (i := src + i) (j := dst + j) (by omega) (by omega)
    · exact (info.source i within).2
  constructor
  · intro offset wide room
    rw [prepared.length] at room
    rw [copySource, prepared.origin]
    apply canRead_of_points
    intro i inside
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact eachReadable (offset + i) (by omega)
  · intro offset wide room
    rw [prepared.length] at room
    rw [copyDestination, prepared.target, targetOffset_add, prepared.mem]
    unfold Memory.canWrite
    rw [allPerm_eq (chunk_stores_perm raw cpu), allPerm_eq info.permissions]
    exact canWrite_slice entry.outputWrite (dst + 8 + offset) (transferBytes wide) (by omega)
  · intro i hi j hj
    rw [prepared.length] at hi hj
    rw [copySource, prepared.origin, info.origin, BitVec.add_assoc, ← BitVec.ofNat_add,
      copyDestination, prepared.target, targetOffset_add]
    exact entry.copy_separate raw (i := src + i) (j := dst + 8 + j) (by omega) (by omega)
  · intro site lane small i inside
    rw [prepared.length] at inside
    rw [copyDestination, prepared.target, targetOffset_add]
    exact entry.output_code site (offset := dst + 8 + i) small (by omega)

structure EmittedChunk (initial : Invocation) (before after : State) (raw : Bool) (dst : Nat)
    (data payload : List UInt8) : Prop where
  pc : after.pc = initial.place.code + 416#64
  image : Loaded initial.place.code after.mem
  sp : after.sp = before.sp
  status : after.status = before.status
  output : after.readReg64 .x24 = targetOffset initial.place (dst + 8 + payload.length)
  bytes : ∀ i, (within : i < (emittedBytes raw data payload).length) →
    after.mem.read8 (targetOffset initial.place (dst + i)) = ((emittedBytes raw data payload)[i]'within).toBitVec
  outside : ∀ a, (∀ i < 8 + payload.length, a ≠ targetOffset initial.place (dst + i)) →
    after.mem.cells a = before.mem.cells a
  permissions : ∀ a, after.mem.perm a = before.mem.perm a
  registers : ∀ i : BitVec 5, i ≠ 9#5 → i ≠ 10#5 → i ≠ 12#5 → i ≠ 13#5 → i ≠ 24#5 →
    after.readReg64 (.gpr i) = before.readReg64 (.gpr i)

set_option maxHeartbeats 8000000 in
def Schedule.emit (s : Invocation) (raw : Bool) (src dst length : Nat) :
    List Snappy.UncompressBlock.ARM64.Access :=
  emitChunk s.place.code (targetOffset s.place dst) raw ++
    copyChunk s.place.code raw ((copyRegion s.place raw).base + BitVec.ofNat 64 src)
      (targetOffset s.place (dst + 8)) length

theorem replay_emit_chunk_observed {s : Invocation} {cpu : State} {raw : Bool} {src dst : Nat} {data payload : List UInt8}
    (entry : Entry s) (info : OutputChunkReady s cpu raw src dst payload)
    (checksum : (cpu.readReg64 .x11).setWidth 32 = (EthLib.Networking.Snappy.maskedCrc ⟨data.toArray⟩).toBitVec)
    (countFits : payload.length + 4 < 2 ^ 64) :
    ∃ finish count, LocalPath s.place.code count (Schedule.emit s raw src dst payload.length) cpu finish ∧ count ≤ 6 * payload.length + 11 ∧
      EmittedChunk s cpu finish raw dst data payload := by
  obtain ⟨copy, setupTicks, moves, small, prepared⟩ := replay_output_copy_ready_observed entry info
  obtain ⟨finish, copyTicks, written, bound, pc, image, copied⟩ :=
    copyChunk_observed (copy_grants entry info prepared) raw (prepared.live.trans info.running) prepared.image prepared.pc
  have progress : copyLength copy = payload.length := prepared.length
  have size := info.sourceFits
  have capacity := info.targetFits
  have targetSize := entry.capacityFits
  have addressed (i : Nat) :
      copyDestination copy i = targetOffset s.place (dst + 8 + i) := by
    rw [copyDestination, prepared.target, targetOffset_add]
  have source (i : Nat) (within : i < payload.length) :
      copy.mem.read8 (copySource copy i) = (payload[i]'within).toBitVec := by
    rw [copySource, prepared.origin]
    have old := (info.source i within).1
    have cells : copy.mem.cells (sourceChunkAt cpu raw + BitVec.ofNat 64 i) =
        cpu.mem.cells (sourceChunkAt cpu raw + BitVec.ofNat 64 i) := by
      rw [prepared.mem]
      apply chunk_stores_outside
      intro j room
      rw [info.origin, BitVec.add_assoc, ← BitVec.ofNat_add, info.output, targetOffset_add]
      exact entry.copy_separate raw (i := src + i) (j := dst + j) (by omega) (by omega)
    simpa only [Memory.read8, cells] using old
  have output : finish.readReg64 .x24 = targetOffset s.place (dst + 8 + payload.length) := by
    rw [copied.destination, progress, addressed]
  have wordFits : (payloadCount cpu raw).toNat + 4 < 2 ^ 64 := by rwa [info.count]
  have preservedHeader (i : Nat) (within : i < 8) :
      finish.mem.cells (targetOffset s.place (dst + i)) = copy.mem.cells (targetOffset s.place (dst + i)) := by
    apply copied.outside
    intro j room
    rw [progress] at room
    rw [addressed, targetOffset, targetOffset]
    intro same
    have equal := congrArg BitVec.toNat ((BitVec.add_right_inj s.place.target.base).mp same)
    have mapped := entry.mapped s.place.target (by simp)
    unfold SupportedExtent at mapped
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at equal
    omega
  rw [prepared.origin, info.origin, prepared.target, progress] at written
  refine ⟨finish, setupTicks + copyTicks, moves.append written, by rw [progress] at bound; omega,
    ⟨pc, image, copied.sp.trans prepared.sp, copied.status.trans prepared.live, output, ?_, ?_, ?_, ?_⟩⟩
  · intro i within
    by_cases header : i < 8
    · have kept : finish.mem.read8 (targetOffset s.place (dst + i)) =
          (chunkStores cpu raw).read8 (targetOffset s.place (dst + i)) := by
        simp only [Memory.read8, preservedHeader i header, ← prepared.mem]
      rw [kept]
      by_cases length : i < 4
      · have tag := chunkHeader_written cpu.mem (cpu.readReg64 .x24) (chunkHeaderWord raw (payloadCount cpu raw))
          (cpu.readReg64 .x11) i length
        rw [info.output] at tag
        rw [chunkStores, info.output, ← targetOffset_add, tag]
        have field := chunkHeader_byte raw (payloadCount cpu raw) wordFits i length
        rw [info.count] at field
        rw [field]
        have h : i < (chunkHeader raw payload.length).length := by simpa using length
        simp only [emittedBytes, List.getElem_append_left (by simp; omega : i <
          (chunkHeader raw payload.length ++ Snappy.FrameCompress.checksumBytes data).length),
          List.getElem_append_left h]
      · let j := i - 4
        have lane : j < 4 := by dsimp [j]; omega
        have offset : 4 + j = i := by dsimp [j]; omega
        have byte := digest_stored cpu.mem (cpu.readReg64 .x24) (chunkHeaderWord raw (payloadCount cpu raw))
          (cpu.readReg64 .x11) j lane
        rw [info.output, offset] at byte
        rw [chunkStores, info.output, ← targetOffset_add, byte]
        have lower : (cpu.readReg64 .x11).extractLsb' (8 * j) 8 =
            (((cpu.readReg64 .x11).setWidth 32).zeroExtend 64).extractLsb' (8 * j) 8 := by
          exact (low_extract (cpu.readReg64 .x11) (8 * j) (by omega)).symm
        rw [lower, checksum, digest_byte data j lane]
        have h : (chunkHeader raw payload.length).length ≤ i := by simp; omega
        simp only [emittedBytes, List.getElem_append_left (by simp; omega : i <
          (chunkHeader raw payload.length ++ Snappy.FrameCompress.checksumBytes data).length),
          List.getElem_append_right h, chunkHeader_length, j]
    · let j := i - 8
      have middle : j < payload.length := by
        simp only [emittedBytes, List.length_append, chunkHeader_length, Snappy.FrameCompress.checksum_length] at within
        dsimp [j]
        omega
      have index : 8 + j = i := by dsimp [j]; omega
      have value := copied.output j (by rwa [progress])
      rw [addressed, Nat.add_assoc, index, source j middle] at value
      have h : (chunkHeader raw payload.length ++ Snappy.FrameCompress.checksumBytes data).length ≤ i := by simp; omega
      simpa only [emittedBytes, List.getElem_append_right h, List.length_append, chunkHeader_length,
        Snappy.FrameCompress.checksum_length, j] using value
  · intro a apart
    have unaffected := copied.outside a (by
      intro i within
      rw [progress] at within
      rw [addressed, Nat.add_assoc]
      exact apart (8 + i) (by omega))
    rw [unaffected, prepared.mem]
    apply chunk_stores_outside
    intro i within
    rw [info.output, targetOffset_add]
    exact apart i (by omega)
  · intro a
    exact (copied.permissions a).trans (prepared.mem ▸ chunk_stores_perm raw cpu a)
  · intro i countReg tagReg sourceReg tempReg targetReg
    have same : finish.readReg64 (.gpr i) = copy.readReg64 (.gpr i) := by
      simp [State.readReg64, RegFile.read, copied.registers i targetReg sourceReg tempReg countReg]
    exact same.trans (prepared.registers i countReg tagReg sourceReg targetReg)

theorem replay_emit_chunk {s : Invocation} {cpu : State} {raw : Bool} {src dst : Nat} {data payload : List UInt8}
    (entry : Entry s) (info : OutputChunkReady s cpu raw src dst payload)
    (checksum : (cpu.readReg64 .x11).setWidth 32 = (EthLib.Networking.Snappy.maskedCrc ⟨data.toArray⟩).toBitVec)
    (countFits : payload.length + 4 < 2 ^ 64) :
    ∃ finish count trace, LocalPath s.place.code count trace cpu finish ∧ count ≤ 6 * payload.length + 11 ∧
      EmittedChunk s cpu finish raw dst data payload := by
  obtain ⟨finish, count, path, bound, fields⟩ := replay_emit_chunk_observed entry info checksum countFits
  exact ⟨finish, count, _, path, bound, fields⟩

end Snappy.FrameCompress.ARM64

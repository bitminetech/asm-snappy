import SnappyProofs.FrameCompress.ARM64Protected
import SnappyProofs.FrameCompress.ARM64Refusal

namespace Snappy.FrameCompress.ARM64

open Arm64 SnappyProofs.ARM64Memory
open Snappy.GetUncompressedLength.ARM64 (StackReadable disjointOffsets)

structure ChecksumEntry (initial : Invocation) (cpu : State) (position width : Nat) : Prop where
  pc : cpu.pc = initial.place.code + 176#64
  running : cpu.status = .Running
  image : Loaded initial.place.code cpu.mem
  saved : cpu.sp = stackFloor initial.cpu
  stack : StackReadable cpu.mem cpu.sp
  source : cpu.readReg64 .x19 = initial.place.source.base
  cursor : cpu.readReg64 .x23 = BitVec.ofNat 64 position
  count : cpu.readReg64 .x25 = BitVec.ofNat 64 width
  immutable : Protected initial cpu.mem
  fits : position + width ≤ initial.place.input.size

theorem Entry.frame_borrowed {s : Invocation} (entry : Entry s) {r : Snappy.ReadLength.ARM64.Region}
    (member : r ∈ borrowed s.place) {localOffset foreignOffset : Nat}
    (localFits : localOffset < 128) (foreignFits : foreignOffset < r.size) :
    r.base + BitVec.ofNat 64 foreignOffset ≠ stackFloor s.cpu + BitVec.ofNat 64 localOffset := by
  exact Ne.symm (disjointOffsets (entry.region_valid (frameRegion s) (by simp))
    (entry.region_valid r (List.mem_append_left _ member))
    (entry.stackSeparate r (List.mem_append_left _ member)) localFits foreignFits)

structure ChecksumComplete (initial : Invocation) (before returned : State) (position width : Nat) : Prop where
  pc : returned.pc = initial.place.code + 196#64
  count : returned.readReg64 .x25 = before.readReg64 .x25
  live : returned.status = .Running
  stack : returned.sp = before.sp
  checksum : returned.mem = (((before.mem.write64 (spanAt before) (sourceOffset initial.place position)).write64
      (spanAt before + 8#64) (BitVec.ofNat 64 width)).write64 (checksumAt before)
        ((EthLib.Networking.Snappy.maskedCrc (chunkBytes initial.place.input position width)).toBitVec.setWidth 64))
  keep : Protected initial returned.mem
  registers : ∀ i : BitVec 5, 19 ≤ i.toNat → i ≠ 30#5 →
    returned.readReg64 (.gpr i) = before.readReg64 (.gpr i)

def Schedule.checksum (s : Invocation) (position width : Nat) : List Snappy.Crc32c.ARM64.Event :=
  let base := crcBase s.place.code
  let frame := stackFloor s.cpu
  Snappy.Crc32c.ARM64.entryEvents base frame (frame + 96#64) ++
    (Snappy.Crc32c.ARM64.loopEvents base frame (sourceOffset s.place position) 0xffffffff#32
      (chunkBytes s.place.input position width).data.toList ++
      Snappy.Crc32c.ARM64.returnEvents base frame (frame + 112#64))

theorem checksum_chunk_observed {s : Invocation} {cpu : State} {position width : Nat}
    (entry : Entry s) (callee : CalleeImages s.place s.cpu.mem) (chunk : ChecksumEntry s cpu position width) :
    ∃ ready returned events,
      LocalPath s.place.code 5 (Schedule.checksumCall s.place.code (stackFloor s.cpu)) cpu ready ∧ Steps (program s.place.code) ready returned ∧
      Snappy.Crc32c.ARM64.CallResult ready returned (chunkBytes s.place.input position width) events ∧
      ChecksumComplete s cpu returned position width ∧ ready.pc = crcBase s.place.code ∧
      Snappy.Crc32c.ARM64.CallInput ready (chunkBytes s.place.input position width) ∧
      events = Schedule.checksum s position width := by
  let bytes := chunkBytes s.place.input position width
  have writable (offset : Nat) (room : offset + 8 ≤ 128) :
      cpu.mem.canWrite (cpu.sp + BitVec.ofNat 64 offset) 8 = true := by
    rw [chunk.saved]
    unfold Memory.canWrite
    rw [allPerm_eq chunk.immutable.permissions]
    exact entry.stackWrite offset room
  obtain ⟨ready, path, prepared⟩ :=
    replay_crc_arguments_observed chunk.image chunk.running chunk.pc
      (entry.frame_sp_aligned chunk.saved) (chunk.saved ▸ entry.code_stack_separate)
      (writable 96 (by decide)) (by simpa [spanAt, BitVec.add_assoc] using writable 104 (by decide))
  have coords : cpu.readReg64 .x19 + cpu.readReg64 .x23 = sourceOffset s.place position := by
    rw [chunk.source, chunk.cursor, sourceOffset]
  have stackApart : ∀ r ∈ borrowed s.place, (frameRegion s).disjoint r :=
    fun r member => entry.stackSeparate r (List.mem_append_left _ member)
  have stackValid := entry.region_valid (frameRegion s) (by simp)
  have frame (offset : Nat) : (frameRegion s).base + BitVec.ofNat 64 offset =
      cpu.sp + BitVec.ofNat 64 offset := by rw [chunk.saved]; rfl
  have keepSpan : Protected s ready.mem := by
    have first := chunk.immutable.store entry (frameRegion s) stackValid stackApart 96 .X64
      (by change 96 + 8 ≤ 128; decide) (cpu.readReg64 .x19 + cpu.readReg64 .x23)
    have both := first.store entry (frameRegion s) stackValid stackApart 104 .X64 (by change 104 + 8 ≤ 128; decide) (cpu.readReg64 .x25)
    rw [prepared.memory]
    simpa only [frame, Memory.writeSized, spanAt, BitVec.add_assoc, show 96#64 + 8#64 = 104#64 from rfl] using both
  have descriptor (offset : Nat) (room : offset + 8 ≤ 128) :
      ready.mem.canRead (cpu.sp + BitVec.ofNat 64 offset) 8 = true := by
    rw [prepared.memory]
    exact write64_keeps_readable _ _ _ _ _ (write64_keeps_readable _ _ _ _ _ (chunk.stack offset room))
  have output : ready.mem.canWrite (checksumAt cpu) 8 = true := by
    rw [prepared.memory, write64_canWrite, write64_canWrite]
    exact writable 112 (by decide)
  have positionFits : position < 2 ^ 64 := by
    have limited := entry.input_size
    have size := chunk.fits
    omega
  have widthFits : width < 2 ^ 64 := by
    have limited := entry.input_size
    have size := chunk.fits
    omega
  have noWrap : (sourceOffset s.place position).toNat + bytes.size < 2 ^ 64 := by
    have source := entry.mapped s.place.source (by simp [borrowed])
    unfold SupportedExtent at source
    have size := chunkBytes_size chunk.fits
    change (sourceOffset s.place position).toNat + (chunkBytes s.place.input position width).size < _
    rw [sourceOffset, size, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt positionFits,
      Nat.mod_eq_of_lt (by have := chunk.fits; have := entry.inputFits; omega)]
    have := chunk.fits
    have := entry.inputFits
    omega
  have outCode : Snappy.Crc32c.ARM64.CodeOutputDisjoint (crcBase s.place.code) (checksumAt cpu) := by
    intro index lane laneFits j limit
    have indexFits : index.val < 20 := index.isLt
    rw [checksumAt, chunk.saved, BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add]
    change _ ≠ stackFloor s.cpu + (BitVec.ofNat 64 112 + BitVec.ofNat 64 j)
    rw [← BitVec.ofNat_add]
    exact entry.frame_borrowed (r := crcRegion s.place) (by simp [borrowed, executable])
      (localOffset := 112 + j) (foreignOffset := 4 * index.val + lane) (by omega) (by change _ < 80; omega)
  have outTable : Snappy.Crc32c.ARM64.TableOutputDisjoint (crcBase s.place.code) (checksumAt cpu) := by
    intro index lane laneFits j limit
    have indexFits := index.isLt
    rw [checksumAt, chunk.saved, BitVec.ofNat_add, ← BitVec.add_assoc (crcBase s.place.code),
      crc_table_base, BitVec.add_assoc (s.place.code + 1056#64), ← BitVec.ofNat_add,
      BitVec.add_assoc (stackFloor s.cpu)]
    change _ ≠ stackFloor s.cpu + (BitVec.ofNat 64 112 + BitVec.ofNat 64 j)
    rw [← BitVec.ofNat_add]
    exact entry.frame_borrowed (r := crcTableRegion s.place) (by simp [borrowed])
      (localOffset := 112 + j) (foreignOffset := 4 * index.val + lane) (by omega) (by change _ < 1024; omega)
  have grants : Checksum.Grants s.place.code cpu ready bytes :=
    ⟨(keepSpan.callee_images callee).crc, descriptor 96 (by decide), by
      simpa [spanAt, BitVec.add_assoc] using descriptor 104 (by decide), by
      rw [chunk.count, BitVec.toNat_ofNat, Nat.mod_eq_of_lt widthFits]
      exact chunkBytes_size chunk.fits, by simpa only [coords] using noWrap, by
      rw [coords]
      exact (keepSpan.source entry).payload position width,
      output, outCode, outTable⟩
  obtain ⟨returned, events, execution, called, pc, stack, checksum⟩ := Checksum.invoke prepared chunk.running grants
  have expectedMem := checksum.trans (congrArg (fun m => m.write64 (checksumAt cpu)
    ((EthLib.Networking.Snappy.maskedCrc bytes).toBitVec.setWidth 64)) prepared.memory)
  have allKept (i : BitVec 5) (preserved : 19 ≤ i.toNat) (other : i ≠ 30#5) :
      returned.readReg64 (.gpr i) = cpu.readReg64 (.gpr i) := by
    have notScratch : ¬Snappy.Crc32c.ARM64.scratch i := by
      unfold Snappy.Crc32c.ARM64.scratch
      bv_omega
    have same := congrArg (fun view : State => view.readReg64 (.gpr i)) called.frame
    have registers : returned.readReg64 (.gpr i) = ready.readReg64 (.gpr i) := by
      simpa [Snappy.Crc32c.ARM64.callerView, notScratch, State.readReg64, RegFile.read] using same
    exact registers.trans (prepared.registers i (by bv_omega) (by bv_omega) (by bv_omega) other)
  have count : returned.readReg64 .x25 = cpu.readReg64 .x25 := allKept 25 (by decide) (by decide)
  have keep : Protected s returned.mem := by
    rw [checksum]
    have preserved := keepSpan.store entry (frameRegion s) stackValid stackApart 112 .X64 (by change 112 + 8 ≤ 128; decide)
      ((EthLib.Networking.Snappy.maskedCrc bytes).toBitVec.setWidth 64)
    simpa only [frame, checksumAt, Memory.writeSized] using preserved
  have actualTrace : events = Schedule.checksum s position width := by
    rw [called.schedule]
    unfold Snappy.Crc32c.ARM64.schedule Snappy.Crc32c.ARM64.cursor Snappy.Crc32c.ARM64.descriptor
      Snappy.Crc32c.ARM64.output Schedule.checksum
    rw [prepared.pc, prepared.stack, prepared.span, prepared.pointer, prepared.output, coords]
    simp only [spanAt, checksumAt, chunk.saved, bytes]
  exact ⟨ready, returned, events, chunk.saved ▸ path, execution, called,
    ⟨pc, count, called.status, stack, by simpa only [coords, chunk.count] using expectedMem, keep, allKept⟩,
    prepared.pc, Checksum.callee_input prepared chunk.running grants, actualTrace⟩

theorem checksum_chunk {s : Invocation} {cpu : State} {position width : Nat}
    (entry : Entry s) (callee : CalleeImages s.place s.cpu.mem) (chunk : ChecksumEntry s cpu position width) :
    ∃ ready returned trace events,
      LocalPath s.place.code 5 trace cpu ready ∧ Steps (program s.place.code) ready returned ∧
      Snappy.Crc32c.ARM64.CallResult ready returned (chunkBytes s.place.input position width) events ∧
      ChecksumComplete s cpu returned position width ∧ ready.pc = crcBase s.place.code ∧
      Snappy.Crc32c.ARM64.CallInput ready (chunkBytes s.place.input position width) := by
  obtain ⟨ready, returned, events, path, execution, checked, facts, pc, usable, _⟩ :=
    checksum_chunk_observed entry callee chunk
  exact ⟨ready, returned, _, events, path, execution, checked, facts, pc, usable⟩

end Snappy.FrameCompress.ARM64

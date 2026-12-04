import SnappyProofs.FrameCompress.ARM64CopySetup
import SnappyProofs.FrameCompress.ARM64HeaderBytes
import SnappyProofs.FrameCompress.ARM64EncodedSpan

namespace Snappy.FrameCompress.ARM64

open Arm64 SnappyProofs.ARM64Memory
open Snappy.ReadLength.ARM64 (Region)
open Snappy.GetUncompressedLength.ARM64 (disjointOffsets)

def targetOffset (place : Placement) (offset : Nat) : Addr :=
  place.target.base + BitVec.ofNat 64 offset

def copyRegion (place : Placement) (raw : Bool) : Region :=
  if raw then place.source else place.scratch

def sourceChunkAt (s : State) (raw : Bool) : Addr :=
  if raw then s.readReg64 .x19 + s.readReg64 .x23 else s.readReg64 .x26

def payloadCount (s : State) (raw : Bool) : Addr :=
  if raw then s.readReg64 .x25 else s.readReg64 .x9

structure OutputChunkReady (initial : Invocation) (cpu : State) (raw : Bool)
    (sourcePosition outputPosition : Nat) (payload : List UInt8) : Prop where
  pc : cpu.pc = initial.place.code + (if raw then 344#64 else 276#64)
  code : Loaded initial.place.code cpu.mem
  running : cpu.status = .Running
  origin : sourceChunkAt cpu raw = (copyRegion initial.place raw).base + BitVec.ofNat 64 sourcePosition
  count : (payloadCount cpu raw).toNat = payload.length
  output : cpu.readReg64 .x24 = targetOffset initial.place outputPosition
  sourceFits : sourcePosition + payload.length ≤ (copyRegion initial.place raw).size
  targetFits : outputPosition + 8 + payload.length ≤ initial.place.outputCapacity
  source : ∀ i, (within : i < payload.length) →
    cpu.mem.read8 (sourceChunkAt cpu raw + BitVec.ofNat 64 i) = (payload[i]'within).toBitVec ∧
    cpu.mem.canRead (sourceChunkAt cpu raw + BitVec.ofNat 64 i) 1 = true
  permissions : ∀ a, cpu.mem.perm a = initial.cpu.mem.perm a

theorem Entry.copy_separate {s : Invocation} (entry : Entry s) (raw : Bool)
    {i j : Nat} (inside : i < (copyRegion s.place raw).size) (room : j < s.place.target.size) :
    (copyRegion s.place raw).base + BitVec.ofNat 64 i ≠ targetOffset s.place j := by
  have dst := entry.region_valid s.place.target (by simp)
  cases raw
  · exact disjointOffsets (entry.region_valid s.place.scratch (by simp)) dst
      (entry.scratchSeparate s.place.target (by simp)) inside room
  · exact Ne.symm (disjointOffsets dst (entry.region_valid s.place.source (by simp [borrowed]))
      (entry.targetSeparate s.place.source (by simp [borrowed])) room inside)

theorem targetOffset_add (place : Placement) (a b : Nat) :
    targetOffset place a + BitVec.ofNat 64 b = targetOffset place (a + b) := by
  simp only [targetOffset, BitVec.ofNat_add, BitVec.add_assoc]

private theorem copySource_add (place : Placement) (raw : Bool) (a b : Nat) :
    (copyRegion place raw).base + BitVec.ofNat 64 a + BitVec.ofNat 64 b =
      (copyRegion place raw).base + BitVec.ofNat 64 (a + b) := by
  simp only [BitVec.ofNat_add, BitVec.add_assoc]

def chunkStores (cpu : State) (raw : Bool) : Memory :=
  (cpu.mem.writeSized .W32 (cpu.readReg64 .x24) (chunkHeaderWord raw (payloadCount cpu raw))).writeSized
    .W32 (cpu.readReg64 .x24 + 4#64) (cpu.readReg64 .x11)

structure OutputCopyReady (initial : Invocation) (cpu copy : State) (raw : Bool)
    (sourcePosition outputPosition : Nat) (payload : List UInt8) : Prop where
  pc : copy.pc = pcAt initial.place.code (copyTop raw true)
  image : Loaded initial.place.code copy.mem
  live : copy.status = cpu.status
  length : copyLength copy = payload.length
  origin : copy.readReg64 .x12 = sourceChunkAt cpu raw
  target : copy.readReg64 .x24 = targetOffset initial.place (outputPosition + 8)
  mem : copy.mem = chunkStores cpu raw
  sp : copy.sp = cpu.sp
  registers : ∀ i : BitVec 5, i ≠ 9#5 → i ≠ 10#5 → i ≠ 12#5 → i ≠ 24#5 →
    copy.readReg64 (.gpr i) = cpu.readReg64 (.gpr i)

set_option maxHeartbeats 7000000 in
theorem replay_output_copy_ready_observed {s : Invocation} {cpu : State} {raw : Bool}
    {sourcePosition outputPosition : Nat} {payload : List UInt8}
    (entry : Entry s) (info : OutputChunkReady s cpu raw sourcePosition outputPosition payload) :
    ∃ copy count, LocalPath s.place.code count (Schedule.emitChunk s.place.code
      (targetOffset s.place outputPosition) raw) cpu copy ∧ count ≤ 7 ∧
      OutputCopyReady s cpu copy raw sourcePosition outputPosition payload := by
  obtain ⟨setup, n, assembled, limit, setupPC, tag, memory, live, sp, regs⟩ :
      ∃ setup n, LocalPath s.place.code n (Schedule.tag s.place.code raw) cpu setup ∧ n ≤ 3 ∧
        setup.pc = s.place.code + (if raw then 356#64 else 284#64) ∧
        setup.readReg64 .x10 = chunkHeaderWord raw (payloadCount cpu raw) ∧
        setup.mem = cpu.mem ∧ setup.status = cpu.status ∧ setup.sp = cpu.sp ∧
        (∀ i : BitVec 5, i ≠ 10#5 → setup.readReg64 (.gpr i) = cpu.readReg64 (.gpr i)) := by
    cases raw
    · obtain ⟨st, replay, pc, tag, mem, run, stack, kept⟩ :=
        replay_compressed_header_word_observed info.code info.running info.pc
      exact ⟨st, 2, replay, by decide, pc, tag, mem, run, stack, kept⟩
    · obtain ⟨st, replay, pc, tag, mem, run, stack, kept⟩ :=
        replay_raw_header_word_observed info.code info.running info.pc
      exact ⟨st, 3, replay, by decide, pc, tag, mem, run, stack, kept⟩
  have setupOut : setup.readReg64 .x24 = targetOffset s.place outputPosition :=
    (regs 24 (by decide)).trans info.output
  have setupDigest : setup.readReg64 .x11 = cpu.readReg64 .x11 := regs 11 (by decide)
  have write : setup.mem.canWrite s.place.target.base s.place.outputCapacity = true := by
    rw [memory]
    unfold Memory.canWrite
    rw [allPerm_eq info.permissions]
    exact entry.outputWrite
  have fits := info.targetFits
  have room := entry.capacityFits
  have first : setup.mem.canWrite (setup.readReg64 .x24) 4 = true := by
    rw [setupOut]
    exact canWrite_slice write outputPosition 4 (by omega)
  have second : (setup.mem.writeSized .W32 (setup.readReg64 .x24) (setup.readReg64 .x10)).canWrite
      (setup.readReg64 .x24 + 4#64) 4 = true := by
    rw [setupOut, targetOffset_add]
    unfold Memory.canWrite
    rw [allPerm_eq (fun a => sized_permissions setup.mem .W32 _ _ a)]
    exact canWrite_slice write (outputPosition + 4) 4 (by omega)
  have firstCode : Loaded s.place.code (setup.mem.writeSized .W32 (setup.readReg64 .x24) (setup.readReg64 .x10)) := by
    rw [memory, setupOut]
    apply info.code.writeSized
    intro site lane inside i within
    rw [targetOffset_add]
    exact entry.output_code site (offset := outputPosition + i) inside (by change i < 4 at within; omega)
  obtain ⟨stored, stores, copyPC, advanced, both, frame, running, storesRegs⟩ :=
    replay_chunk_header_stores_observed raw (memory ▸ info.code) (live.trans info.running) setupPC first firstCode second
  have storedCode : Loaded s.place.code stored.mem := by
    rw [both, setupOut, targetOffset_add]
    have code : Loaded s.place.code (setup.mem.writeSized .W32 (targetOffset s.place outputPosition) (setup.readReg64 .x10)) := by
      simpa only [setupOut] using firstCode
    apply code.writeSized
    intro site lane inside i within
    rw [targetOffset_add]
    exact entry.output_code site (offset := outputPosition + 4 + i) inside (by change i < 4 at within; omega)
  obtain ⟨copy, prepared, layout⟩ :=
    replay_copy_setup_observed raw storedCode (running.trans (live.trans info.running)) copyPC
  have source : copy.readReg64 .x12 = sourceChunkAt cpu raw := by
    rw [layout.src]
    have x19 : stored.readReg64 .x19 = cpu.readReg64 .x19 := (storesRegs 19 (by decide)).trans (regs 19 (by decide))
    have x23 : stored.readReg64 .x23 = cpu.readReg64 .x23 := (storesRegs 23 (by decide)).trans (regs 23 (by decide))
    have x26 : stored.readReg64 .x26 = cpu.readReg64 .x26 := (storesRegs 26 (by decide)).trans (regs 26 (by decide))
    simp [sourceChunkAt, x19, x23, x26]
  have len : copyLength copy = payload.length := by
    unfold copyLength
    rw [layout.count, ← info.count]
    have x25 : stored.readReg64 .x25 = cpu.readReg64 .x25 := (storesRegs 25 (by decide)).trans (regs 25 (by decide))
    have x9 : stored.readReg64 .x9 = cpu.readReg64 .x9 := (storesRegs 9 (by decide)).trans (regs 9 (by decide))
    simp [payloadCount, x25, x9]
  have out : copy.readReg64 .x24 = targetOffset s.place (outputPosition + 8) := by
    rw [layout.dst, advanced, setupOut, targetOffset_add]
  rw [setupOut] at stores
  refine ⟨copy, n + 2 + (if raw then 2 else 1), (assembled.append stores).append prepared,
    by cases raw <;> simp <;> omega,
    ⟨layout.pc, layout.mem ▸ storedCode, layout.live.trans (running.trans live), len, source, out, ?_,
      layout.sp.trans (frame.trans sp), ?_⟩⟩
  · rw [layout.mem, both, memory, tag, setupDigest, setupOut, ← info.output, chunkStores]
  · intro i countReg tagReg sourceReg targetReg
    exact (layout.registers i countReg sourceReg).trans ((storesRegs i targetReg).trans (regs i tagReg))

theorem replay_output_copy_ready {s : Invocation} {cpu : State} {raw : Bool}
    {sourcePosition outputPosition : Nat} {payload : List UInt8}
    (entry : Entry s) (info : OutputChunkReady s cpu raw sourcePosition outputPosition payload) :
    ∃ (copy : State) (count : Nat) (trace : List Snappy.UncompressBlock.ARM64.Access), LocalPath s.place.code count trace cpu copy ∧ count ≤ 7 ∧
      OutputCopyReady s cpu copy raw sourcePosition outputPosition payload := by
  obtain ⟨copy, count, path, limit, fields⟩ := replay_output_copy_ready_observed entry info
  exact ⟨copy, count, _, path, limit, fields⟩

end Snappy.FrameCompress.ARM64

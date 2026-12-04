import SnappyProofs.FrameUncompress.ARM64RawLimits
import SnappyProofs.FrameUncompress.ARM64OutputSlice
import SnappyProofs.FrameUncompress.ARM64RawOwnership
import SnappyProofs.FrameUncompress.ARM64LocalTrace

namespace Snappy.FrameUncompress.ARM64

open Arm64 SnappyProofs.ARM64Memory
open Snappy.ReadLength.ARM64 (containsOffset)
open Snappy.UncompressBlock.ARM64 (Access ByteView StoresAt)

set_option maxRecDepth 25000
set_option maxHeartbeats 7600000

structure PayloadAt (origin : Invocation) (s : State) (used : Nat) (out chunk : ByteArray) (size : Nat) : Prop where
  checksum : ChecksumSlice origin s (24 + out.size) chunk
  ready : LoopReady origin (s.setPC (origin.code + 88#64)) used out
  pc : s.pc = origin.code + 368#64
  bodySize : (s.readReg64 .x28).toNat = size
  fits : used + 4 + size ≤ origin.bytes.size
  room : out.size + chunk.size ≤ origin.length
  digest : s.mem.read32 (s.sp + 128#64) =
    origin.cpu.mem.read32 (origin.data + BitVec.ofNat 64 (used + 4))

def StoresChunk (origin : Invocation) (offset : Nat) (chunk : ByteArray) (trace : List Access) : Prop :=
  ∀ i < chunk.size, StoresAt trace (origin.output + BitVec.ofNat 64 (offset + i))

theorem StoresChunk.append {origin : Invocation} {offset : Nat} {chunk : ByteArray} {trace : List Access}
    (stores : StoresChunk origin offset chunk trace) (after : List Access) :
    StoresChunk origin offset chunk (trace ++ after) := by
  intro i fits
  obtain ⟨w, observed, kind, lane⟩ := stores i fits
  exact ⟨w, List.mem_append_left _ observed, kind, lane⟩

private def rawSetupSchedule : List (Nat × List LocalAccess) :=
  [(57, []), (58, [⟨.write, 112, 8⟩, ⟨.write, 120, 8⟩])]

set_option linter.unusedSimpArgs false in
private theorem rawSetupTrace {base : Addr} {s : State}
    (setup : WrapperSteps base (rawSetupRows s) s (rawCopyReady s)) :
    NativeTrace (rawSetupRows s) = localTrace base s.sp rawSetupSchedule := by
  have data57 : nativeData (⟨57, by decide⟩, s) = [] := by
    have pure : (decoded ⟨57, by decide⟩).any noData = true := by decide +kernel
    rw [nativeData, nativeNoData (⟨57, by decide⟩, s) pure]
    rfl
  have store : decoded ⟨58, by decide⟩ = some (.stp .W64 .x9 .x14 (.Offset .sp 112)) := by decide +kernel
  have wide : (RegWidth.W64 == RegWidth.W32) = false := by decide
  have sp : ((s.writeReg64 .x9 (s.readReg64 .x27 + s.readReg64 .x25)).advancePC).sp = s.sp := rfl
  rw [indexedNativeTraceActual setup]
  simp only [indexedNativeTrace, rawSetupRows, List.flatMap_cons, List.flatMap_nil, data57, nativeData,
    nativeRow, store, Option.map_some, Option.getD_some, nativeAccess, evalAddrMode, State.readReg64,
    wide, ite_false, sp, List.drop_succ_cons, List.drop_zero, List.cons_append, List.nil_append,
    List.append_nil, localTrace, rawSetupSchedule, LocalAccess.atStack, List.map_cons, List.map_nil, address,
    BitVec.add_assoc]
  rfl

private theorem rawSetupOwned {origin : Invocation} {s : State} (entry : Entry origin)
    (frame : FrameReady origin s) (setup : WrapperSteps origin.code (rawSetupRows s) s (rawCopyReady s))
    (earlier : List Access) : Owned origin earlier (NativeTrace (rawSetupRows s)) := by
  apply nativeGrantsOwned entry setup _ earlier
  apply localTraceGrants entry (liveFrameBase entry frame) (rawSetupTrace setup)
  intro site scheduled access inside
  simp only [rawSetupSchedule, List.mem_cons, List.not_mem_nil, or_false] at scheduled
  rcases scheduled with rfl | rfl <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at inside
  rcases inside with rfl | rfl <;> decide

def rawPayloadTrace (origin : Invocation) (used previous length : Nat) : List Access :=
  localTrace origin.code (frameRegion origin).base rawSetupSchedule ++
    (rawWideTrace origin.code (origin.data + BitVec.ofNat 64 (used + 8))
      (origin.output + BitVec.ofNat 64 (24 + previous)) 0 length ++ sequentialFetch origin.code [70])

theorem rawPayloadTracePublic {l r : Invocation} (same : PublicEq l r) (u p n : Nat) :
    rawPayloadTrace l u p n = rawPayloadTrace r u p n := by
  simp only [rawPayloadTrace, frameRegion, same.code, same.stack, same.data, same.output]

private theorem betweenWords {s : State} {w v : Nat} (wide : w + 8 < 2 ^ 64 ∧ v + 4 < 2 ^ 64) (different : v + 4 ≤ w ∨ w + 8 ≤ v) (value : Addr) :
    (s.mem.write64 (s.sp + BitVec.ofNat 64 w) value).read32
      (s.sp + BitVec.ofNat 64 v) = s.mem.read32 (s.sp + BitVec.ofNat 64 v) := by
  apply write64_read32_outside
  intro j small i within alias
  rw [BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add] at alias
  have h := congrArg BitVec.toNat ((BitVec.add_right_inj s.sp).mp alias)
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h
  omega

private theorem setupFirst {origin : Invocation} {s : State} {used size : Nat} {out : ByteArray}
    (entry : Entry origin) (raw : RawReady origin s used out size) :
    let first := s.setMem (s.mem.write64 (s.sp + 112#64) (s.readReg64 .x27 + s.readReg64 .x25))
    FrameReady origin s ∧ FrameReady origin first ∧ MemoryFrame origin first.mem := by
  let value := s.readReg64 .x27 + s.readReg64 .x25
  let first := s.setMem (s.mem.write64 (s.sp + 112#64) value)
  have f := raw.ready.frame
  have frame : FrameReady origin s := ⟨f.image, f.running, f.saved, f.frame, f.aligned, f.readable, f.vectors⟩
  have slot := localFrameWord entry frame (offset := 112) (by decide)
  have initial : MemoryFrame origin s.mem := raw.ready.memory
  have memory : MemoryFrame origin first.mem := initial.writeWord entry (by simp [mutableRegions]) slot value
  exact ⟨frame, frame.afterLocalWord (after := first) entry rfl rfl rfl 112 (by decide) (by decide) value rfl memory, memory⟩

theorem copyRawPayload {origin : Invocation} {s : State} {used size : Nat} {out : ByteArray}
    (entry : Entry origin) (raw : RawReady origin s used out size)
    (supplied : s.mem.read32 (s.sp + 128#64) = origin.cpu.mem.read32 (origin.data + BitVec.ofNat 64 (used + 4))) :
    let chunk := rawChunkBytes origin (used + 8) (size - 4)
    ∃ final count trace, ActualPath origin count trace s final ∧ count ≤ 6 * (size - 4) + 6 ∧
      chunk.size = size - 4 ∧ PayloadAt origin final used out chunk size ∧
        StoresChunk origin (24 + out.size) chunk trace ∧ (∀ earlier, Owned origin earlier trace) ∧
        trace = rawPayloadTrace origin used out.size (size - 4) := by
  let before := rawCopyReady s
  let chunk := rawChunkBytes origin (used + 8) (size - 4)
  let cursor := s.readReg64 .x27 + s.readReg64 .x25
  let length := s.readReg64 .x14
  let first := s.setMem (s.mem.write64 (s.sp + 112#64) cursor)
  let trace := NativeTrace (rawSetupRows s)
  obtain ⟨setup, pc, memory, slices, rows⟩ := rawSetup entry raw
  obtain ⟨initial, opened, openedMemory⟩ := setupFirst entry raw
  have frame : FrameReady origin before := opened.afterLocalWord (after := before) entry rfl rfl rfl 120 (by decide)
    (by decide) length (rawDescriptorMemory s) memory
  have width : copyLength before = size - 4 := by
    change (s.readReg64 .x14).toNat = _
    exact raw.payloadSize
  have sizeEq : chunk.size = size - 4 := by
    have fit := raw.inSource
    have room := raw.hasChecksum
    simp only [chunk, rawChunkBytes, ByteArray.size_extract]
    omega
  obtain ⟨final, count, more, copied, cost, result⟩ :=
    replayRawPayload (s := before) entry memory slices frame.running pc
  have bounds : 24 + out.size + chunk.size ≤ (outputRegion origin).size := by
    rw [sizeEq]
    have fits : 24 + out.size + copyLength before ≤ (outputRegion origin).size := slices.targetFits
    rwa [width] at fits
  have effect : OutputChange origin before.mem final.mem out.size chunk.size := by
    refine ⟨bounds, ?_⟩
    intro address outside
    apply result.progress.outside
    intro i within alias
    have h : i < chunk.size := by rwa [width, ← sizeEq] at within
    have valid : (outputSuffix origin out.size chunk.size).valid := Nat.le_of_lt (sliceEnd entry.outputEnd bounds)
    apply outside
    rw [alias]
    have point := containsOffset valid (i := i) (width := 1) (by change i + 1 ≤ chunk.size; omega) (by decide)
    have base : before.readReg64 .x9 = (outputSuffix origin out.size chunk.size).base := slices.output
    rwa [copyDestination, base]
  have post := frame.afterOutput (after := final) entry effect result.memory result.progress.sp
    result.progress.status result.progress.vectors
  have registers : SameLoopRegisters final (s.setPC (origin.code + 88#64)) := by
    intro i lo hi
    have keep := result.progress.registers i (by intro bad; subst i; contradiction)
      (by intro bad; subst i; contradiction) (by intro bad; subst i; contradiction)
      (by intro bad; subst i; contradiction)
    have noCursor : i ≠ 9#5 := by intro bad; subst i; contradiction
    have step : before.regs.regs i = s.regs.regs i := by
      simp [before, rawCopyReady, Snappy.GetUncompressedLength.ARM64.savePair, State.setMem,
        State.advancePC, State.writeReg64, RegFile.write, noCursor]
    exact keep.trans step
  have oldBytes : ByteView before.mem (origin.output + 24#64) out := by
    rw [rawDescriptorMemory]
    have room : 24 + out.size ≤ origin.capacity := by have := raw.ready.enough; have := raw.ready.outputRange; omega
    exact outputViewAfterLocalWord entry opened (offset := 120) (by decide) length room
      (outputViewAfterLocalWord entry initial (offset := 112) (by decide) cursor room raw.ready.view)
  have capWord : before.mem.read64 origin.output = origin.cpu.mem.read64 origin.output := by
    have firstCap := outputCapacityAfterLocalWord entry initial (offset := 112) (by decide) cursor
    have nextCap := outputCapacityAfterLocalWord entry opened (offset := 120) (by decide) length
    rw [rawDescriptorMemory]
    exact nextCap.trans (firstCap.trans raw.ready.capacity)
  have sameCapacity := (effect.capacity entry).trans capWord
  have oldBytes := effect.previous entry rfl oldBytes
  have ready := raw.ready.resume post result.memory registers oldBytes sameCapacity
  obtain ⟨ptrWord, lengthWord, cursorReg, _, _⟩ := rawDescriptorValues s
  have descriptor : final.mem.read64 (final.sp + 112#64) = origin.output + BitVec.ofNat 64 (24 + out.size) := by
    rw [result.progress.sp, effect.stackWord entry (localFrameWord entry frame (offset := 112) (by decide))]
    exact ptrWord.trans (cursorReg.symm.trans slices.output)
  have extent : (final.mem.read64 (final.sp + 120#64)).toNat = chunk.size := by
    rw [result.progress.sp, effect.stackWord entry (localFrameWord entry frame (offset := 120) (by decide))]
    change ((rawCopyReady s).mem.read64 (s.sp + 120#64)).toNat = chunk.size
    rw [lengthWord, raw.payloadSize, sizeEq]
  have bytes : ByteView final.mem (origin.output + BitVec.ofNat 64 (24 + out.size)) chunk := by
    have ptr : before.readReg64 .x9 = origin.output + BitVec.ofNat 64 (24 + out.size) := slices.output
    simpa only [ptr, width] using result.bytes
  have sizeReg : (final.readReg64 .x28).toNat = size := by
    have eq := result.progress.registers 28 (by decide) (by decide) (by decide) (by decide)
    change final.readReg64 .x28 = s.readReg64 .x28 at eq
    rw [eq]
    exact raw.bodySize
  have digest : final.mem.read32 (final.sp + 128#64) =
      origin.cpu.mem.read32 (origin.data + BitVec.ofNat 64 (used + 4)) := by
    rw [result.progress.sp]
    have word := localFrameWord entry frame (offset := 128) (by decide)
    have saved : final.mem.read32 (before.sp + 128#64) = before.mem.read32 (before.sp + 128#64) := by
      apply read32_eq_of_cells
      intro i small
      exact effect.stackCell entry (regionLane (entry.valid _ (by simp [mutableRegions])) word (by omega))
    rw [saved, rawDescriptorMemory]
    have firstKept := betweenWords (s := first) (w := 120) (v := 128) (by decide) (by decide) length
    have secondKept := betweenWords (s := s) (w := 112) (v := 128) (by decide) (by decide) cursor
    exact firstKept.trans (secondKept.trans supplied)
  refine ⟨final, 2 + count, trace ++ more, setup.append copied, ?_, sizeEq,
    ⟨⟨post, result.memory, descriptor, extent, bounds, bytes⟩, ready, result.pc, sizeReg, raw.inSource, ?_, digest⟩, ?_, ?_, ?_⟩
  · rw [width] at cost
    omega
  · rw [sizeEq]
    exact raw.inOutput
  · intro i inside
    have fits : i < copyLength before := by rwa [width, ← sizeEq]
    obtain ⟨write, found, kind, lanes⟩ := result.stores i fits
    refine ⟨write, List.mem_append_right _ found, kind, ?_⟩
    change Touched write (copyDestination before i) at lanes
    rw [copyDestination, slices.output, BitVec.add_assoc, ← BitVec.ofNat_add] at lanes
    exact lanes
  · intro earlier
    exact (rawSetupOwned entry initial rows earlier).join (rawChunkOwned entry slices result)
  · change NativeTrace (rawSetupRows s) ++ more = _
    rw [rawPayloadTrace, rawSetupTrace rows, liveFrameBase entry initial, result.schedule, slices.input, slices.output, width]

end Snappy.FrameUncompress.ARM64

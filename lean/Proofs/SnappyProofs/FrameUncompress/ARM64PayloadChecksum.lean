import SnappyProofs.FrameUncompress.ARM64ChecksumReplay

namespace Snappy.FrameUncompress.ARM64

open Arm64 SnappyProofs.ARM64Memory SnappyReference EthLib.Networking.Snappy
open Snappy.UncompressBlock.ARM64 (Access ByteView stableState)

set_option maxRecDepth 24000
set_option maxHeartbeats 7600000

private theorem countKeeps {base : Addr} {s : State} {i : BitVec 5}
    (lo : 19 ≤ i.toNat) (hi : i.toNat ≤ 28) (other : i ≠ 25#5) :
    (countDecoded base s).regs.regs i = s.regs.regs i := by
  have no9 : i ≠ 9#5 := by intro same; subst i; contradiction
  simp [countDecoded, readStack64, State.setPC, State.advancePC, State.writeReg64, RegFile.write, no9, other]

def payloadCheckTrace (origin : Invocation) (previous : Nat) (supplied : BitVec 32) (chunk : ByteArray) : List Access :=
  checksumTrace origin (24 + previous) chunk ++
    if supplied = (maskedCrc chunk).toBitVec then
      localTrace origin.code (frameRegion origin).base countSchedule ++ sequentialFetch origin.code [113, 114, 115, 116]
    else []

theorem payloadCheckTracePublic {left right : Invocation} (same : PublicEq left right) (previous : Nat)
    (supplied : BitVec 32) (chunk : ByteArray) :
    payloadCheckTrace left previous supplied chunk = payloadCheckTrace right previous supplied chunk := by
  rw [payloadCheckTrace, payloadCheckTrace, checksumTracePublic same]
  simp only [frameRegion, same.code, same.stack]

theorem checkPayload (verified : CalleeProofs) {origin : Invocation} {s : State}
    {used size : Nat} {out chunk : ByteArray}
    (entry : Entry origin) (payload : PayloadAt origin s used out chunk size)
    {earlier : List Access} (written : StoresChunk origin (24 + out.size) chunk earlier) :
    ∃ final count trace, ActualPath origin count trace s final ∧ count ≤ 8 * chunk.size + 28 ∧
      Owned origin earlier trace ∧
      if origin.cpu.mem.read32 (origin.data + BitVec.ofNat 64 (used + 4)) = (maskedCrc chunk).toBitVec then
        LoopReady origin final (used + 4 + size) (out ++ chunk) ∧
          trace = checksumTrace origin (24 + out.size) chunk ++
            (localTrace origin.code (frameRegion origin).base countSchedule ++ sequentialFetch origin.code [113, 114, 115, 116])
      else LoopFailure origin final .checksum ∧ trace = checksumTrace origin (24 + out.size) chunk := by
  let digest := (maskedCrc chunk).toBitVec.setWidth 64
  let supplied := origin.cpu.mem.read32 (origin.data + BitVec.ofNat 64 (used + 4))
  let f := payload.checksum.frame
  obtain ⟨mid, n, trace, path, time, result, replay⟩ :=
    verifyChunkChecksum verified entry f.image f.running payload.pc (fromChecksumSlice entry payload.checksum)
  have own := checksumOwned entry payload.checksum written replay
  have actual := checksumTraceActual entry payload.checksum replay
  have base := localFrameWord entry f (offset := 96) (by decide)
  have memory : MemoryFrame origin mid.mem := by
    rw [result.memory]
    exact payload.checksum.memory.writeWord entry (by simp [mutableRegions]) base digest
  have vec : mid.vregs = s.vregs := by
    have preserved := congrArg State.vregs result.stable
    exact preserved
  have frame : FrameReady origin mid :=
    f.afterLocalWord (after := mid) entry result.stack (result.running.trans f.running.symm) vec
      96 (by decide) (by decide) digest result.memory memory
  have cap : mid.mem.read64 origin.output = origin.cpu.mem.read64 origin.output := by
    rw [result.memory, outputCapacityAfterLocalWord entry f (offset := 96) (by decide) digest]
    exact payload.ready.capacity
  have branch := result.branch
  rw [payload.digest] at branch
  by_cases same : supplied = (maskedCrc chunk).toBitVec
  · have pc : mid.pc = origin.code + 396#64 := by rwa [ite_eq_left same] at branch
    have location := localFrameWord entry frame (offset := 120) (by decide)
    have read := memory.readGrant entry (region := frameRegion origin) (by simp) _ _ (by decide) location
    have counted := countDecodedBytes frame.image frame.running pc frame.aligned read
    let last := countDecoded origin.code mid
    have lastMemory : MemoryFrame origin last.mem := memory
    have lastFrame : FrameReady origin last :=
      ⟨frame.image, frame.running, frame.saved, frame.frame, frame.aligned, frame.readable, frame.vectors⟩
    have slen : (mid.mem.read64 (mid.sp + 120#64)).toNat = chunk.size := by
      rw [result.stack, result.memory, write64_read64_slot _ s.sp digest 120 96 (by decide) (by decide) (by decide) (by decide)]
      exact payload.checksum.length
    have oldCount : (mid.readReg64 .x25).toNat = out.size :=
      (congrArg (fun a : Addr => a.toNat) (result.registers 25 (by decide) (by decide))).trans payload.ready.produced
    have produced : (last.readReg64 .x25).toNat = (out ++ chunk).size := by
      rw [countDecodedValue, BitVec.toNat_add, slen, oldCount, ByteArray.size_append, Nat.mod_eq_of_lt]
      have endAt := entry.outputEnd
      have maximum := payload.ready.enough
      have room := payload.room
      change origin.output.toNat + max 8 origin.capacity < 2 ^ 64 at endAt
      omega
    have saved (i : BitVec 5) (lo : 19 ≤ i.toNat) (hi : i.toNat ≤ 27) (neq : i ≠ 25#5) :
        last.regs.regs i = s.regs.regs i :=
      (countKeeps lo (by omega) neq).trans (result.registers i lo (by omega))
    have sizeTag : (last.readReg64 .x28).toNat = size := by
      have h : last.readReg64 .x28 = s.readReg64 .x28 :=
        (countKeeps (by decide) (by decide) (by decide)).trans (result.registers 28 (by decide) (by decide))
      rw [h]
      exact payload.bodySize
    have quota := payload.ready.enough
    have room := payload.room
    have oldView : ByteView mid.mem (origin.output + 24#64) out := by
      rw [result.memory]
      exact outputViewAfterLocalWord entry f (offset := 96) (by decide) digest (by omega) payload.ready.view
    have newView : ByteView mid.mem (origin.output + 24#64 + BitVec.ofNat 64 out.size) chunk := by
      intro i within
      have valid := entry.valid (outputRegion origin) (by simp [mutableRegions])
      have window := Snappy.ReadLength.ARM64.containsOffset valid (i := 24 + out.size + i) (width := 1)
        (by have h := payload.checksum.bounds; omega) (by decide)
      have eq : origin.output + BitVec.ofNat 64 (24 + out.size + i) =
          origin.output + 24#64 + BitVec.ofNat 64 out.size + BitVec.ofNat 64 i := by
        simp only [BitVec.ofNat_add, BitVec.add_assoc]
      change (outputRegion origin).contains ⟨origin.output + BitVec.ofNat 64 (24 + out.size + i), 1⟩ at window
      rw [eq] at window
      have stable := outputCellAfterLocalWord entry f (offset := 96) (by decide) digest window
      rw [result.memory, Memory.read8, stable]
      have byte := payload.checksum.bytes i within
      simpa only [BitVec.ofNat_add, ← BitVec.add_assoc, Memory.read8] using byte
    have assembled : ByteView last.mem (origin.output + 24#64) (out ++ chunk) := outputAppend oldView newView
    have normalized : FrameReady origin (last.setPC (origin.code + 88#64)) :=
      ⟨lastFrame.image, lastFrame.running, lastFrame.saved, lastFrame.frame, lastFrame.aligned, lastFrame.readable, lastFrame.vectors⟩
    have invariant : LoopReady origin (last.setPC (origin.code + 88#64)) used (out ++ chunk) := by
      refine ⟨rfl, normalized, lastMemory,
        (saved 19 (by decide) (by decide) (by decide)).trans payload.ready.input,
        (congrArg (fun a : Addr => a.toNat) (saved 20 (by decide) (by decide) (by decide))).trans payload.ready.sourceSize,
        (congrArg (fun a : Addr => a.toNat) (saved 21 (by decide) (by decide) (by decide))).trans payload.ready.wanted,
        (saved 22 (by decide) (by decide) (by decide)).trans payload.ready.output,
        (saved 23 (by decide) (by decide) (by decide)).trans payload.ready.report,
        (congrArg (fun a : Addr => a.toNat) (saved 24 (by decide) (by decide) (by decide))).trans payload.ready.index,
        produced, (saved 26 (by decide) (by decide) (by decide)).trans payload.ready.first,
        (saved 27 (by decide) (by decide) (by decide)).trans payload.ready.outputData,
        payload.ready.inputRange, ?_, quota, assembled, cap⟩
      rwa [ByteArray.size_append]
    obtain ⟨more, next, ready, nextOwned, nextTrace⟩ := advanceLoop (s := last) entry invariant rfl sizeTag payload.fits
    have countOwn := countTraceOwned entry frame counted (earlier ++ trace)
    have ownership := (own.join countOwn).join (nextOwned (earlier ++ (trace ++ NativeTrace (countRows mid))))
    refine ⟨_, n + 3 + 4, _, (path.append (wrapperNativePath entry counted)).append next, by omega, ownership, ?_⟩
    rw [ite_eq_left same]
    refine ⟨ready, ?_⟩
    rw [actual, countTraceActual counted, liveFrameBase entry frame, nextTrace, List.append_assoc]
  · have pc : mid.pc = refusalAddress origin.code .checksum := by
      change mid.pc = origin.code + 528#64
      rwa [ite_eq_right same] at branch
    refine ⟨mid, n, trace, path, by omega, own, ?_⟩
    rw [ite_eq_right same]
    exact ⟨⟨frame, memory, pc, by decide, cap⟩, actual⟩

end Snappy.FrameUncompress.ARM64

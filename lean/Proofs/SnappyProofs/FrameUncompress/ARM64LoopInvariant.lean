import SnappyProofs.FrameUncompress.ARM64Begin
import SnappyProofs.FrameUncompress.ARM64HeaderPrefix

namespace Snappy.FrameUncompress.ARM64

open Arm64
open Snappy.UncompressBlock.ARM64 (Access ByteView)

set_option maxRecDepth 24000
set_option maxHeartbeats 6000000

structure LoopReady (origin : Invocation) (s : State) (consumed : Nat) (decoded : ByteArray) : Prop where
  atLoop : s.pc = origin.code + 88#64
  frame : FrameReady origin s
  memory : MemoryFrame origin s.mem
  input : s.readReg64 .x19 = origin.data
  sourceSize : (s.readReg64 .x20).toNat = origin.bytes.size
  wanted : (s.readReg64 .x21).toNat = origin.length
  output : s.readReg64 .x22 = origin.output
  report : s.readReg64 .x23 = origin.consumed
  index : (s.readReg64 .x24).toNat = consumed
  produced : (s.readReg64 .x25).toNat = decoded.size
  first : s.readReg64 .x26 = if consumed = 0 then 1#64 else 0#64
  outputData : s.readReg64 .x27 = origin.output + 24#64
  inputRange : consumed ≤ origin.bytes.size
  outputRange : decoded.size ≤ origin.length
  enough : 24 + origin.length ≤ origin.capacity
  view : ByteView s.mem (origin.output + 24#64) decoded
  capacity : s.mem.read64 origin.output = origin.cpu.mem.read64 origin.output

private theorem capacityKeepsRegisters (base : Addr) (s : State) :
    SameLoopRegisters (capacityResult base s) s := by
  intro i low high
  have other : i ≠ 9#5 := by intro bad; subst i; contradiction
  by_cases small : (s.readReg64 .x9).toNat < 24 <;>
    simp [capacityResult, small, checkHeader, checkLength, subtractFlags, State.setPC, State.advancePC,
      State.setPState, State.writeReg64, RegFile.write, loopRegisters, other]

theorem beginChunkLoop {origin : Invocation} (entry : Entry origin) (enough : 24 + origin.length ≤ origin.capacity) :
    ∃ count events, ActualPath origin count events origin.cpu (loopStart (afterCapacity origin)) ∧
      count ≤ 22 ∧ (∀ earlier, Owned origin earlier events) ∧
      events = capacityEntryTrace origin ++ sequentialFetch origin.code [18, 19, 20, 21] ∧
      LoopReady origin (loopStart (afterCapacity origin)) 0 ByteArray.empty := by
  obtain ⟨count, trace, path, initialCount, prefixOwned, prefixTrace, route⟩ := enteredCapacityPath entry
  have allowed : ¬origin.capacity < 24 + origin.length := by omega
  rw [ite_eq_right allowed] at route
  let ready := afterCapacity origin
  have frame := capacityReady entry
  obtain ⟨setupRows, setup, setupCount, loopPC, setupSites⟩ := startLoop frame.image frame.running route
  obtain ⟨initializes, setupOwned⟩ := stepsOnly entry setup setupSites (by decide +kernel)
  have live := capacityKeepsRegisters origin.code (captured origin)
  obtain ⟨_, input, bytes, wanted, output, report, _⟩ := initialArguments entry
  have kept (i : BitVec 5) (lo : 19 ≤ i.toNat) (hi : i.toNat ≤ 23) :
      (loopStart ready).regs.regs i = (captured origin).regs.regs i := by
    have observed := live i lo (by omega)
    change ready.regs.regs i = (captured origin).regs.regs i at observed
    have r24 : i ≠ 24#5 := by intro eq; subst i; contradiction
    have r25 : i ≠ 25#5 := by intro eq; subst i; contradiction
    have r26 : i ≠ 26#5 := by intro eq; subst i; contradiction
    have r27 : i ≠ 27#5 := by intro eq; subst i; contradiction
    simpa [loopStart, firstChunk, outputCursor, inputCursor, outputStart,
      State.advancePC, State.writeReg64, RegFile.write, r24, r25, r26, r27] using observed
  have liveInput : (loopStart ready).readReg64 .x19 = origin.data :=
    (kept 19 (by decide) (by decide)).trans input
  have size : ((loopStart ready).readReg64 .x20).toNat = origin.bytes.size :=
    (congrArg (fun value : Addr => value.toNat) (kept 20 (by decide) (by decide))).trans bytes
  have requested : ((loopStart ready).readReg64 .x21).toNat = origin.length :=
    (congrArg (fun value : Addr => value.toNat) (kept 21 (by decide) (by decide))).trans wanted
  have ptr : (loopStart ready).readReg64 .x22 = origin.output :=
    (kept 22 (by decide) (by decide)).trans output
  have result : (loopStart ready).readReg64 .x23 = origin.consumed :=
    (kept 23 (by decide) (by decide)).trans report
  have offset : (loopStart ready).readReg64 .x27 = origin.output + 24#64 := by
    have h : ready.readReg64 .x22 = origin.output := (live 22 (by decide) (by decide)).trans output
    change ready.readReg64 .x22 + 24#64 = _
    rw [h]
  have memory : MemoryFrame origin (loopStart ready).mem := by
    change MemoryFrame origin ready.mem
    rw [capacityMemory]
    exact enteredMemoryFrame entry
  have writable : FrameReady origin (loopStart ready) :=
    ⟨frame.image, frame.running, frame.saved, frame.frame, frame.aligned, frame.readable, frame.vectors⟩
  have sizeWord : (loopStart ready).mem.read64 origin.output = origin.cpu.mem.read64 origin.output := by
    change ready.mem.read64 origin.output = _
    rw [capacityMemory]
    have outside := entry.mutableSeparate
    change [frameRegion origin, outputRegion origin, consumedRegion origin].Pairwise _ at outside
    have apart : (frameRegion origin).disjoint (outputRegion origin) :=
      (List.pairwise_cons.mp outside).1 _ (by simp)
    have valid := entry.valid (outputRegion origin) (by simp [mutableRegions])
    have fits : 0 + 8 ≤ (outputRegion origin).size := by change 8 ≤ max 8 origin.capacity; omega
    have same := initialWordStable entry apart valid fits
    change (prologue origin.cpu).mem.read64 (origin.output + 0#64) =
      origin.cpu.mem.read64 (origin.output + 0#64) at same
    simpa only [BitVec.add_zero] using same
  refine ⟨_, _, path.append initializes, by omega, (fun e => (prefixOwned e).join (setupOwned _)),
    by rw [prefixTrace], loopPC, writable, memory,
    liveInput, size, requested, ptr, result, rfl, rfl, rfl, offset, Nat.zero_le _, Nat.zero_le _,
    enough, ?_, sizeWord⟩
  intro i bound
  change i < 0 at bound
  omega

end Snappy.FrameUncompress.ARM64

import SnappyProofs.FrameUncompress.ARM64PackedChunk
import SnappyProofs.FrameUncompress.ARM64PackedTrace

namespace Snappy.FrameUncompress.ARM64

open Arm64 SnappyReference SnappyProofs.ARM64Memory
open Snappy.ReadLength.ARM64 (containsOffset)
open Snappy.UncompressBlock.ARM64 (Access ByteView OutputByte returnedReference stableState)

set_option maxRecDepth 26000
set_option maxHeartbeats 8500000

private def describedBlock (s : State) : State :=
  localStore (localStore (localStore (localStore s 96 (elementAddress s)) 104 (elementCount s))
    112 (chunkOutput s)) 120 (s.readReg64 .x4)

private theorem describedBlockMemory (base : Addr) (s : State) :
    (blockState base s).mem = (describedBlock s).mem := by
  rw [blockMemory]
  rfl

private theorem describedBlockReady {origin : Invocation} {s : State} {used : Nat} {out : ByteArray}
    (entry : Entry origin) (ready : LoopReady origin (s.setPC (origin.code + 88#64)) used out) :
    LoopReady origin ((describedBlock s).setPC (origin.code + 88#64)) used out :=
  (((ready.writeTemporary entry 96 (by decide) (by decide) (elementAddress s)).writeTemporary entry
    104 (by decide) (by decide) (elementCount s)).writeTemporary entry
    112 (by decide) (by decide) (chunkOutput s)).writeTemporary entry 120 (by decide) (by decide) (s.readReg64 .x4)

private theorem blockCallKeepsRegisters (base : Addr) (s : State) (i : BitVec 5)
    (lo : 19 ≤ i.toNat) (hi : i.toNat ≤ 28) : (blockState base s).regs.regs i = s.regs.regs i := by
  have n0 : i ≠ 0#5 := by intro h; subst i; contradiction
  have n1 : i ≠ 1#5 := by intro h; subst i; contradiction
  have n2 : i ≠ 2#5 := by intro h; subst i; contradiction
  have n3 : i ≠ 3#5 := by intro h; subst i; contradiction
  have n9 : i ≠ 9#5 := by intro h; subst i; contradiction
  have n30 : i ≠ 30#5 := by intro h; subst i; contradiction
  simp [blockState, blockDescriptorState, setBlockOutputArg, setBlockInputArg, saveBlockOutput, setBlockOutput,
    saveBlockInput, shrinkBlockInput, skipBlockPreamble, pullBlockInput, Snappy.GetUncompressedLength.ARM64.pullPair,
    Snappy.GetUncompressedLength.ARM64.savePair, State.writeReg64, State.setMem, State.setPC, State.advancePC,
    RegFile.write, n0, n1, n2, n3, n9, n30]

private theorem blockKeepsDigest (base : Addr) (s : State) :
    (blockState base s).mem.read32 (s.sp + 128#64) = s.mem.read32 (s.sp + 128#64) := by
  have stable (mem : Memory) (offset : Nat) (below : offset + 8 ≤ 128) (value : Addr) :
      (mem.write64 (s.sp + BitVec.ofNat 64 offset) value).read32 (s.sp + 128#64) = mem.read32 (s.sp + 128#64) := by
    apply write64_read32_outside
    intro i read j write bad
    rw [BitVec.add_assoc, BitVec.add_assoc] at bad
    have equality := congrArg BitVec.toNat ((BitVec.add_right_inj s.sp).mp bad)
    simp only [← BitVec.ofNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 128 + i < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : offset + j < 2 ^ 64)] at equality
    omega
  rw [describedBlockMemory]
  change ((((s.mem.write64 (s.sp + 96#64) (elementAddress s)).write64 (s.sp + 104#64) (elementCount s)).write64
    (s.sp + 112#64) (chunkOutput s)).write64 (s.sp + 120#64) (s.readReg64 .x4)).read32 (s.sp + 128#64) = _
  rw [stable _ 120 (by decide), stable _ 112 (by decide), stable _ 104 (by decide), stable _ 96 (by decide)]

theorem decodeChunkPayload (verified : CalleeProofs) {origin : Invocation} {s : State}
    {used size declared taken : Nat} {out : ByteArray} (entry : Entry origin)
    (pre : ParsedAt origin s used out size declared taken (readChunkBytes origin (used + 8) (size - 4)))
    (start : s.pc = origin.code + 328#64) (bounds : out.size + declared ≤ origin.length) :
    let elements := (readChunkBytes origin (used + 8) (size - 4)).drop taken
    ∃ final count trace, ActualPath origin count trace s final ∧
      count ≤ (6 * declared + 500) * (size - 4 - taken) + 21 ∧
      (∀ earlier, Owned origin earlier trace) ∧
      PackedTrace origin (used + 8 + taken) (size - 4 - taken) out.size declared elements s.pstate trace ∧
      match uncompressBlock elements declared with
      | .error _ => LoopFailure origin final .corrupt
      | .ok chunk => chunk.size = declared ∧ PayloadAt origin final used out chunk size ∧
          StoresChunk origin (24 + out.size) chunk trace := by
  let elements := (readChunkBytes origin (used + 8) (size - 4)).drop taken
  let live := blockState origin.code s
  let packed := describedBlock s
  have input := packedChunkSlices pre bounds
  have slots := blockGrantsFromSlices entry input
  have source := packedChunkBytes entry pre input
  let layout := blockLayout origin.code s
  have read := pre.ready.memory.readGrant entry (region := frameRegion origin) (by simp)
  obtain ⟨writable, separate⟩ := localStackGrants entry input.frame pre.ready.memory
  obtain ⟨final, count, trace, blockTrace, path, cost, exit, result, own, foreign, abi, permitted, readable, replay⟩ :=
    invokeChunkBlock verified entry input.frame.image input.frame.running start input.frame.aligned
      (read _ _ (by decide) (localFrameWord entry input.frame (offset := 96) (by decide)))
      (read _ _ (by decide) (localFrameWord entry input.frame (offset := 104) (by decide)))
      writable separate slots
  obtain ⟨_, running, _, _, ref⟩ := result
  have prepared := describedBlockReady (s := s) entry pre.ready
  have atPacked := liveFrameOf prepared
  have between : OutputChange origin packed.mem final.mem out.size declared := by
    refine ⟨input.destinationRoom, ?_⟩
    intro a outside
    have effect := foreign a
    change final.mem.cells a = packed.mem.cells a
    rw [← describedBlockMemory origin.code s]
    apply effect
    intro touched
    obtain ⟨i, within, eq⟩ := touched
    rw [layout.outputSize, input.destinationSize] at within
    rw [layout.outputBase, input.destination] at eq
    have valid : (outputSuffix origin out.size declared).valid := Nat.le_of_lt (sliceEnd entry.outputEnd input.destinationRoom)
    exact outside (eq ▸ containsOffset valid (i := i) (width := 1) (by change i + 1 ≤ declared; omega) (by decide))
  have memory : MemoryFrame origin final.mem := by
    refine ⟨?_, ?_, ?_⟩
    · intro a outside
      have ownWrite : ¬(outputSuffix origin out.size declared).contains ⟨a, 1⟩ := by
        intro overlaps
        exact outside ⟨outputRegion origin, by simp [mutableRegions],
          sliceContains entry.outputEnd input.destinationRoom overlaps⟩
      exact (between.cells a ownWrite).trans (prepared.memory.cells a outside)
    · intro a
      have prior : live.mem.perm a = origin.cpu.mem.perm a := by
        rw [describedBlockMemory]
        exact prepared.memory.permissions a
      exact (permitted a).trans prior
    · intro a width initial
      have prior : live.mem.canRead a width = true := by
        rw [describedBlockMemory]
        exact prepared.memory.readable a width initial
      exact readable a width prior
  have savedSP : final.sp = packed.sp := by
    have h := congrArg State.sp abi.stable
    exact h.trans (blockRegisters origin.code s).2.2.2.1
  have vec : final.vregs = packed.vregs := by
    have h := congrArg State.vregs abi.stable
    exact h
  have frame := atPacked.afterOutput (after := final) entry between memory savedSP
    (running.trans atPacked.running.symm) vec
  have registers (i : BitVec 5) (lo : 19 ≤ i.toNat) (hi : i.toNat ≤ 28) :
      final.regs.regs i = s.regs.regs i := (abi.registers i (by omega)).trans (blockCallKeepsRegisters origin.code s i lo hi)
  have ready := pre.ready.resume frame memory (fun i lo hi => registers i lo (by omega))
    (between.previous entry rfl prepared.view) ((between.capacity entry).trans prepared.capacity)
  have say := handleBlockStatus (s := final) frame.image running exit
  let after := blockStatusTest origin.code final
  have stable := transferReady (before := final) (after := after) ready rfl rfl rfl rfl (fun _ _ _ => rfl)
  have fullPath := path.append (wrapperNativePath entry say)
  let statusRow : Row := (⟨91, by decide⟩, final)
  have pureStatus : ∀ row : Row, row ∈ [statusRow] → (decoded row.1).any noData = true := by
    intro row member
    obtain rfl := List.mem_singleton.mp member
    change (decoded ⟨91, by decide⟩).any noData = true
    decide +kernel
  have ownsStatus (earlier : List Access) := nativeGrantsOwned entry say (NativeGrants.onlyFetch pureStatus) (earlier ++ trace)
  have owns (earlier : List Access) := (blockInvocationOwned entry input replay own (earlier := earlier)).join (ownsStatus earlier)
  have tracePacked : PackedTrace origin (used + 8 + taken) (size - 4 - taken) out.size declared elements s.pstate
      (trace ++ NativeTrace [statusRow]) := by
    refine ⟨s, final, trace, blockTrace, input, replay, source, rfl, ?_⟩
    rw [checkedSitesTrace say pureStatus] <;> rfl
  have upper : count + 1 ≤ (6 * declared + 500) * (size - 4 - taken) + 21 := by
    rw [input.sourceSize, input.destinationSize] at cost
    omega
  have evaluated : (match uncompressBlock elements declared with
    | .ok chunk => final.readReg64 .x0 = 0#64 ∧
        ByteView final.mem (origin.output + BitVec.ofNat 64 (24 + out.size)) chunk ∧
        final.mem.canRead (origin.output + BitVec.ofNat 64 (24 + out.size)) chunk.size = true ∧
        Snappy.UncompressBlock.ARM64.ResultLayout live final
    | .error _ => final.readReg64 .x0 = 2#64) := by
    have bytes : Snappy.UncompressBlock.ARM64.sourceBytes (blockState origin.code s) = elements := source
    rw [← input.destination, ← layout.outputBase, ← input.destinationSize, ← layout.outputSize, ← bytes]
    unfold Snappy.UncompressBlock.ARM64.reference at ref
    generalize uncompressBlock (Snappy.UncompressBlock.ARM64.sourceBytes (blockState origin.code s))
      (Snappy.UncompressBlock.ARM64.outputSize (blockState origin.code s)) = decodedResult at ref ⊢
    cases decodedResult <;> exact ref
  change ∃ final count trace, ActualPath origin count trace s final ∧
      count ≤ (6 * declared + 500) * (size - 4 - taken) + 21 ∧
      (∀ earlier, Owned origin earlier trace) ∧
      PackedTrace origin (used + 8 + taken) (size - 4 - taken) out.size declared elements s.pstate trace ∧
      match uncompressBlock elements declared with
      | .error _ => LoopFailure origin final .corrupt
      | .ok chunk => chunk.size = declared ∧ PayloadAt origin final used out chunk size ∧
          StoresChunk origin (24 + out.size) chunk trace
  cases decoded : uncompressBlock elements declared with
  | error why =>
    rw [decoded] at evaluated
    have refusal : after.pc = refusalAddress origin.code .corrupt := by
      change after.pc = origin.code + 488#64
      simp [after, blockStatusTest, evaluated, State.setPC]
    exact ⟨after, count + 1, _, fullPath, upper, owns, tracePacked, checkedLoopFailure stable _ refusal (by decide)⟩
  | ok chunk =>
    rw [decoded] at evaluated
    have len := decodedLength decoded
    have next : after.pc = origin.code + 368#64 := by simp [after, blockStatusTest, evaluated.1, State.setPC]
    have afterFrame := liveFrameOf stable
    have descriptor (offset : Nat) (fits : offset + 8 ≤ 144) :
        after.mem.read64 (after.sp + BitVec.ofNat 64 offset) = live.mem.read64 (s.sp + BitVec.ofNat 64 offset) := by
      change final.mem.read64 (final.sp + BitVec.ofNat 64 offset) = _
      rw [savedSP, between.stackWord entry (localFrameWord entry atPacked fits), describedBlockMemory]
      rfl
    have pointer : after.mem.read64 (after.sp + 112#64) = origin.output + BitVec.ofNat 64 (24 + out.size) :=
      (descriptor 112 (by decide)).trans ((blockWords origin.code s).2.2.1.trans input.destination)
    have extent : (after.mem.read64 (after.sp + 120#64)).toNat = chunk.size := by
      rw [descriptor 120 (by decide), (blockWords origin.code s).2.2.2, input.destinationSize, len]
    have amount : (after.readReg64 .x28).toNat = size := by
      have h : after.readReg64 .x28 = s.readReg64 .x28 := registers 28 (by decide) (by decide)
      rw [h]
      exact pre.body
    have digest : after.mem.read32 (after.sp + 128#64) =
        origin.cpu.mem.read32 (origin.data + BitVec.ofNat 64 (used + 4)) := by
      change final.mem.read32 (final.sp + 128#64) = _
      rw [savedSP]
      have same : final.mem.read32 (packed.sp + 128#64) = packed.mem.read32 (packed.sp + 128#64) := by
        apply read32_eq_of_cells
        intro i small
        exact between.stackCell entry (regionLane (entry.valid _ (by simp [mutableRegions]))
          (localFrameWord entry atPacked (offset := 128) (by decide)) (by omega))
      rw [same, ← describedBlockMemory]
      exact (blockKeepsDigest origin.code s).trans pre.digest
    refine ⟨after, count + 1, _, fullPath, upper, owns, tracePacked, len,
      ⟨⟨afterFrame, memory, pointer, extent, ?_, evaluated.2.1⟩, stable, next, amount, pre.inSource, ?_, digest⟩,
      (blockInvocationStores input replay evaluated.1 len).append _⟩
    · rw [len]
      exact input.destinationRoom
    · rwa [len]

end Snappy.FrameUncompress.ARM64

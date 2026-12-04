import SnappyProofs.FrameUncompress.ARM64LocalStores
import SnappyProofs.FrameUncompress.ARM64SourceSlice
import SnappyProofs.ReadLength
import SnappyProofs.FrameUncompress.ARM64ReaderReplay
import SnappyProofs.ReadLength.ARM64Canonical

namespace Snappy.FrameUncompress.ARM64

open Arm64 SnappyReference SnappyProofs.ARM64Memory
open Snappy.ReadLength.ARM64 (CallState callReference callABI callerFrame)
open Snappy.GetUncompressedLength.ARM64 (pullPair)
open Snappy.UncompressBlock.ARM64 (Access)

set_option maxRecDepth 25000
set_option maxHeartbeats 7900000

private def preparedReader (s : State) : State :=
  localStore (localStore s 96 (s.readReg64 .x12)) 104 (s.readReg64 .x14)

private theorem preparedReaderMem (base : Addr) (s : State) :
    (readerState base s).mem = (preparedReader s).mem := by
  simp [readerState, readerArguments, readerResultArg, readerInputArg, localSpan, preparedReader, localStore,
    Snappy.GetUncompressedLength.ARM64.savePair, State.setMem, State.setPC, State.writeReg64,
    State.advancePC, BitVec.add_assoc]

private theorem preparedReaderLoop {origin : Invocation} {s : State} {used : Nat} {out : ByteArray}
    (entry : Entry origin) (ready : LoopReady origin (s.setPC (origin.code + 88#64)) used out) :
    LoopReady origin ((preparedReader s).setPC (origin.code + 88#64)) used out :=
  (ready.writeTemporary entry 96 (by decide) (by decide) (s.readReg64 .x12)).writeTemporary entry
    104 (by decide) (by decide) (s.readReg64 .x14)

private theorem readerStack {origin : Invocation} {s : State} {last : CallState} {input : List UInt8}
    (abi : callABI (readerInvocation origin.code s input) last) :
    last.cpu.sp = s.sp ∧ last.cpu.vregs = s.vregs ∧
      ∀ i : BitVec 5, 19 ≤ i.toNat → i.toNat ≤ 28 → last.cpu.regs.regs i = s.regs.regs i := by
  have stack := congrArg State.sp abi.1
  have vectors := congrArg State.vregs abi.1
  refine ⟨stack, vectors, ?_⟩
  intro i lo hi
  have head := congrArg (fun a : State => a.regs.regs i) abi.1
  have no31 : i ≠ 31#5 := by intro eq; subst i; contradiction
  have no0 : i ≠ 0#5 := by intro eq; subst i; contradiction
  have no1 : i ≠ 1#5 := by intro eq; subst i; contradiction
  have no30 : i ≠ 30#5 := by intro eq; subst i; contradiction
  have no8 : ¬i.toNat ≤ 8 := by omega
  simpa [callerFrame, readerInvocation, readerState, readerArguments, readerResultArg, readerInputArg,
    localSpan, State.setPC, State.setMem, State.advancePC, State.writeReg64, RegFile.read, RegFile.write,
    no0, no1, no8, no30, no31] using head

structure ParsedAt (origin : Invocation) (s : State) (used : Nat) (out : ByteArray) (size declared consumed : Nat)
    (input : List UInt8) : Prop where
  ready : LoopReady origin (s.setPC (origin.code + 88#64)) used out
  declaredValue : (s.readReg64 .x4).toNat = declared
  count : (s.readReg64 .x5).toNat = consumed
  body : (s.readReg64 .x28).toNat = size
  inSource : used + 4 + size ≤ origin.bytes.size
  hasChecksum : 4 ≤ size
  beginWord : s.mem.read64 (s.sp + 96#64) = origin.data + BitVec.ofNat 64 (used + 8)
  sizeWord : (s.mem.read64 (s.sp + 104#64)).toNat = size - 4
  digest : s.mem.read32 (s.sp + 128#64) =
    origin.cpu.mem.read32 (origin.data + BitVec.ofNat 64 (used + 4))
  parsed : readLength input = some (declared, consumed)

private theorem readerDigestStable (s : State) (value length declared used : Addr) :
    ((((s.mem.write64 (s.sp + 96#64) value).write64 (s.sp + 104#64) length).write64
      (s.sp + 112#64) declared).write64 (s.sp + 120#64) used).read32 (s.sp + 128#64) =
      s.mem.read32 (s.sp + 128#64) := by
  have outside (m : Memory) (offset : Nat) (small : offset + 8 ≤ 128) (val : Addr) :
      (m.write64 (s.sp + BitVec.ofNat 64 offset) val).read32 (s.sp + 128#64) =
        m.read32 (s.sp + 128#64) := by
    apply write64_read32_outside
    intro i inRead j inWrite alias
    rw [BitVec.add_assoc, BitVec.add_assoc] at alias
    have h := congrArg BitVec.toNat ((BitVec.add_right_inj s.sp).mp alias)
    simp only [← BitVec.ofNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : 128 + i < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : offset + j < 2 ^ 64)] at h
    omega
  rw [outside _ 120 (by decide), outside _ 112 (by decide), outside _ 104 (by decide), outside _ 96 (by decide)]

structure PreambleTrace (origin : Invocation) (before : State) (input : List UInt8) (trace : List Access) : Prop where
  replay : ∃ last head events, ReaderReplay origin before input last head events ∧
    trace = head ++ (sequentialFetch origin.code [75] ++
      if (readLength input).isSome then localTrace origin.code (frameRegion origin).base readerLoadSchedule else [])

def preambleSchedule (origin : Invocation) (used : Nat) (input : List UInt8) : List Access :=
  let base := readerBase origin.code
  let stack := (frameRegion origin).base
  let source := origin.data + BitVec.ofNat 64 (used + 8)
  let accepted := (readLength input).isSome
  let events := Snappy.ReadLength.ARM64.prologue base stack (stack + 96#64) ++
    Snappy.ReadLength.ARM64.loopSchedule base stack source 5 0 input ++
    Snappy.ReadLength.ARM64.epilogue base stack (stack + 112#64) accepted
  (localTrace origin.code stack readerSetupSchedule ++ events.flatMap readerAccess) ++
    (sequentialFetch origin.code [75] ++ (if accepted then localTrace origin.code stack readerLoadSchedule else []))

theorem preambleTraceActual {origin : Invocation} {s : State} {used size : Nat} {out : ByteArray}
    {trace : List Access} (entry : Entry origin) (data : DataAt origin s used out 0 size)
    (cert : PreambleTrace origin s (readChunkBytes origin (used + 8) (size - 4)) trace) :
    trace = preambleSchedule origin used (readChunkBytes origin (used + 8) (size - 4)) := by
  let input := readChunkBytes origin (used + 8) (size - 4)
  obtain ⟨finish, head, events, replay, result⟩ := cert.replay
  obtain ⟨_, ran⟩ := replay.runs
  obtain ⟨_, canonical, _⟩ := Snappy.ReadLength.ARM64.callCanonical replay.typed ran
  have stack := liveFrameBase entry (liveFrameOf data.ready)
  rw [result, replay.observed, readerSetupTraceActual replay.setup, canonical, Snappy.ReadLength.ARM64.expectedTrace]
  change (localTrace origin.code s.sp readerSetupSchedule ++
      (Snappy.ReadLength.ARM64.prologue (readerBase origin.code) s.sp (s.sp + 96#64) ++
        Snappy.ReadLength.ARM64.loopSchedule (readerBase origin.code) s.sp (s.readReg64 .x12) 5 0 input ++
        Snappy.ReadLength.ARM64.epilogue (readerBase origin.code) s.sp (s.sp + 112#64) (readLength input).isSome).flatMap readerAccess) ++
      _ = _
  rw [stack, data.payload]
  rfl

theorem preambleSchedulePublic {l r : Invocation} (same : PublicEq l r) (used : Nat) (input : List UInt8) :
    preambleSchedule l used input = preambleSchedule r used input := by
  simp only [preambleSchedule, frameRegion, same.code, same.stack, same.data]

private theorem readerStatusTrace {origin : Invocation} {s : State} (entry : Entry origin)
    (path : WrapperSteps origin.code [(⟨75, by decide⟩, s)] s (readerStatusTest origin.code s)) :
    ActualPath origin 1 (sequentialFetch origin.code [75]) s (readerStatusTest origin.code s) ∧
      ∀ earlier, Owned origin earlier (sequentialFetch origin.code [75]) :=
  stepsOnly entry path rfl (by decide +kernel)

theorem readCompressedPreamble (verified : CalleeProofs) {origin : Invocation} {s : State}
    {used size : Nat} {out : ByteArray} (entry : Entry origin) (data : DataAt origin s used out 0 size) :
    let input := readChunkBytes origin (used + 8) (size - 4)
    ∃ final count trace, ActualPath origin count trace s final ∧ count ≤ 88 ∧
      (∀ earlier, Owned origin earlier trace) ∧ PreambleTrace origin s input trace ∧
      match readLength input with
      | none => LoopFailure origin final .corrupt
      | some (declared, consumed) => final.pc = origin.code + 308#64 ∧ ParsedAt origin final used out size declared consumed input := by
  let input := readChunkBytes origin (used + 8) (size - 4)
  let frame := liveFrameOf data.ready
  have fits : used + 8 + (s.readReg64 .x14).toNat ≤ origin.bytes.size := by
    rw [data.payloadSize]
    have := data.inSource
    have := data.hasChecksum
    omega
  have source : ReaderSlice origin s (used + 8) := ⟨frame, data.ready.memory, data.payload, fits⟩
  have reader : ReaderGrants origin.code s input := by
    have typed := readerGrantsOfSlice entry source
    rw [data.payloadSize] at typed
    exact typed
  obtain ⟨writable, separate⟩ := localStackGrants entry frame data.ready.memory
  obtain ⟨last, n, trace, events, path, cost, pc, running, reference, footprint, abi, effects, replay⟩ :=
    invokeChunkReader verified (s := s) entry frame.image frame.running data.pc frame.aligned writable separate reader
  have owned := readerInvocationOwned entry source
    (by simpa only [data.payloadSize] using replay) (by simpa only [data.payloadSize] using footprint)
  obtain ⟨stack, vectors, regs⟩ := readerStack abi
  have status : last.cpu.status = s.status := running.trans frame.running.symm
  have loopRegs : SameLoopRegisters last.cpu s := fun i lo hi => regs i lo (by omega)
  have stored := preparedReaderLoop (s := s) entry data.ready
  have words := readerArgumentsWords origin.code s
  change (match readLength input with
    | none => last.cpu.readReg64 .x0 = 2#64 ∧ last.cpu.mem = (readerState origin.code s).mem
    | some (declared, took) => last.cpu.readReg64 .x0 = 0#64 ∧
        last.cpu.mem = ((readerState origin.code s).mem.write64 (s.sp + 112#64) (BitVec.ofNat 64 declared)).write64
          (s.sp + 112#64 + 8#64) (BitVec.ofNat 64 took)) at reference
  let after := readerStatusTest origin.code last.cpu
  change ∃ final count trace, ActualPath origin count trace s final ∧ count ≤ 88 ∧
    (∀ earlier, Owned origin earlier trace) ∧ PreambleTrace origin s input trace ∧
    match readLength input with
    | none => LoopFailure origin final .corrupt
    | some (declared, taken) => final.pc = origin.code + 308#64 ∧ ParsedAt origin final used out size declared taken input
  cases decision : readLength input with
  | none =>
    rw [decision] at reference
    have stable : LoopReady origin (last.cpu.setPC (origin.code + 88#64)) used out :=
      transferReady (before := preparedReader s) stored (reference.2.trans (preparedReaderMem origin.code s))
        stack status vectors loopRegs
    have step := handleReaderStatus (s := last.cpu) stable.frame.image running pc
    obtain ⟨statusPath, statusOwned⟩ := readerStatusTrace entry step
    have branch : after.pc = refusalAddress origin.code .corrupt := by
      change after.pc = origin.code + 488#64
      simp [after, readerStatusTest, reference.1, State.setPC]
    have ready := transferReady (after := after) stable rfl rfl rfl rfl (fun _ _ _ => rfl)
    refine ⟨after, n + 1, _, path.append statusPath, by omega,
      (fun earlier => (owned earlier).join (statusOwned _)), ⟨last, trace, events, replay, ?_⟩,
      checkedLoopFailure ready _ branch (by decide)⟩
    simp [decision]
  | some pair =>
    obtain ⟨declared, taken⟩ := pair
    rw [decision] at reference
    let withResult := localStore (localStore (preparedReader s) 112 (BitVec.ofNat 64 declared)) 120 (BitVec.ofNat 64 taken)
    have withWords : LoopReady origin (withResult.setPC (origin.code + 88#64)) used out :=
      (stored.writeTemporary entry 112 (by decide) (by decide) _).writeTemporary entry 120 (by decide) (by decide) _
    have newMemory : last.cpu.mem = withResult.mem := by
      rw [reference.2, preparedReaderMem, BitVec.add_assoc]
      rfl
    have stable : LoopReady origin (last.cpu.setPC (origin.code + 88#64)) used out :=
      transferReady (before := withResult) withWords newMemory stack status vectors loopRegs
    have step := handleReaderStatus (s := last.cpu) stable.frame.image running pc
    obtain ⟨statusPath, statusOwned⟩ := readerStatusTrace entry step
    have branch : after.pc = origin.code + 304#64 := by
      simp [after, readerStatusTest, reference.1, State.setPC]
    have intermediate := transferReady (after := after) stable rfl rfl rfl rfl (fun _ _ _ => rfl)
    have facts := liveFrameOf intermediate
    have readable := intermediate.memory.readGrant entry (region := frameRegion origin) (by simp)
    have returns := loadPreambleResult (s := after) facts.image running branch facts.aligned
      (readable _ _ (by decide) (localFrameWord entry facts (offset := 112) (by decide)))
      (readable _ _ (by decide) (localFrameWord entry facts (offset := 120) (by decide)))
    let final := loadDecodedPreamble after
    have untouched : SameLoopRegisters final after := by
      intro i lo hi
      have no4 : i ≠ 4#5 := by intro w; subst i; contradiction
      have no5 : i ≠ 5#5 := by intro w; subst i; contradiction
      simp [final, loadDecodedPreamble, pullPair, loopRegisters, State.advancePC, State.writeReg64, RegFile.write, no4, no5]
    have ready := transferReady (after := final) intermediate rfl rfl rfl rfl untouched
    have atNext : final.pc = origin.code + 308#64 := by
      simp [final, loadDecodedPreamble, pullPair, State.advancePC, State.writeReg64, branch, BitVec.add_assoc]
    have ⟨low, high⟩ := loadPreambleWords after
    have parsed := Snappy.ReadLength.reference_result_invariants decision
    have width : input.length = size - 4 := by
      exact dataSliceSize (by have := data.inSource; have := data.hasChecksum; omega)
    have lengthSmall : taken < 2 ^ 64 := by have := parsed.2.2.1; omega
    have readWord : after.mem = withResult.mem := newMemory
    have readStack : after.sp = s.sp := stack
    have lo : (final.readReg64 .x4).toNat = declared := by
      rw [low, readWord, readStack]
      change ((((preparedReader s).mem.write64 (s.sp + 112#64) (BitVec.ofNat 64 declared)).write64
        (s.sp + 120#64) (BitVec.ofNat 64 taken)).read64 _).toNat = _
      rw [SnappyProofs.ARM64Memory.write64_read64_slot _ s.sp _ 112 120 (by decide) (by decide) (by decide) (by decide),
        ite_eq_right (by decide : (112 : Nat) ≠ 120), SnappyProofs.ARM64Memory.write64_read64_same,
        BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := parsed.1; omega)]
    have hi : (final.readReg64 .x5).toNat = taken := by
      rw [high, readWord, readStack]
      change ((((preparedReader s).mem.write64 (s.sp + 112#64) (BitVec.ofNat 64 declared)).write64
        (s.sp + 120#64) (BitVec.ofNat 64 taken)).read64 _).toNat = _
      rw [SnappyProofs.ARM64Memory.write64_read64_same, BitVec.toNat_ofNat, Nat.mod_eq_of_lt lengthSmall]
    have box : (final.readReg64 .x28).toNat = size := by
      have same : final.readReg64 .x28 = s.readReg64 .x28 := (regs 28 (by decide) (by decide))
      rw [same]
      exact data.bodySize
    have spanWord (offset : Nat) (within : offset + 8 ≤ 112) (aligned : offset % 8 = 0) :
        final.mem.read64 (final.sp + BitVec.ofNat 64 offset) =
          (readerState origin.code s).mem.read64 (s.sp + BitVec.ofNat 64 offset) := by
      change last.cpu.mem.read64 (last.cpu.sp + BitVec.ofNat 64 offset) = _
      rw [stack, reference.2, BitVec.add_assoc, show (112#64 + 8#64) = 120#64 from rfl]
      rw [SnappyProofs.ARM64Memory.write64_read64_slot _ s.sp _ offset 120 (by omega) (by decide) aligned (by decide),
        ite_eq_right (by omega : offset ≠ 120),
        SnappyProofs.ARM64Memory.write64_read64_slot _ s.sp _ offset 112 (by omega) (by decide) aligned (by decide),
        ite_eq_right (by omega : offset ≠ 112)]
    have pointer : final.mem.read64 (final.sp + 96#64) = origin.data + BitVec.ofNat 64 (used + 8) :=
      (spanWord 96 (by decide) (by decide)).trans (words.2.2.2.1.trans data.payload)
    have length : (final.mem.read64 (final.sp + 104#64)).toNat = size - 4 :=
      (congrArg (fun a : Addr => a.toNat) ((spanWord 104 (by decide) (by decide)).trans words.2.2.2.2)).trans data.payloadSize
    have digest : final.mem.read32 (final.sp + 128#64) =
        origin.cpu.mem.read32 (origin.data + BitVec.ofNat 64 (used + 4)) := by
      change last.cpu.mem.read32 (last.cpu.sp + 128#64) = _
      rw [stack, newMemory]
      exact (readerDigestStable s _ _ _ _).trans data.digest
    have loadOwned := readerLoadOwned entry facts returns
    refine ⟨final, n + 1 + 1, _, (path.append statusPath).append (wrapperNativePath entry returns), by omega,
      (fun earlier => ((owned earlier).join (statusOwned _)).join (loadOwned _)),
      ⟨last, trace, events, replay, ?_⟩, atNext,
      ready, lo, hi, box, data.inSource, data.hasChecksum, pointer, length, digest, decision⟩
    rw [readerLoadTraceActual returns, liveFrameBase entry facts, decision, List.append_assoc]
    rfl

end Snappy.FrameUncompress.ARM64

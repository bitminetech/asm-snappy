import SnappyProofs.FrameUncompress.ARM64ChecksumSchedule
import SnappyProofs.FrameUncompress.ARM64ScalarRows
import SnappyProofs.FrameUncompress.ARM64RawPayload

namespace Snappy.FrameUncompress.ARM64

open Arm64
open Snappy.UncompressBlock.ARM64 (Access StoresAt)

set_option maxRecDepth 22000
set_option maxHeartbeats 7200000

private def fetchAt (base : Addr) (index : Nat) : Access :=
  ⟨.fetch, base + BitVec.ofNat 64 (4 * index), 4⟩

private def readAt (stack : Addr) (offset : Nat) : Access :=
  ⟨.read, stack + BitVec.ofNat 64 offset, 4⟩

def checksumTestTrace (base stack : Addr) : List Access :=
  [fetchAt base 95, readAt stack 96, fetchAt base 96, readAt stack 128,
    fetchAt base 97, fetchAt base 98]

private theorem checksumSetupPure (s : State) : ∀ row ∈ checksumEntryRows s,
    (decoded row.1).any noData = true := by
  intro row placed
  simp only [checksumEntryRows, List.mem_cons, List.not_mem_nil, or_false] at placed
  rcases placed with rfl | rfl | rfl
  · change (decoded ⟨92, by decide⟩).any noData = true
    decide +kernel
  · change (decoded ⟨93, by decide⟩).any noData = true
    decide +kernel
  · change (decoded ⟨94, by decide⟩).any noData = true
    decide +kernel

set_option linter.unusedSimpArgs false in
private theorem checksumTestTraceActual {base : Addr} {s : State} (pc : s.pc = base + 380#64) :
    NativeTrace (checksumTestRows s) = checksumTestTrace base s.sp := by
  have D95 : decoded ⟨95, by decide⟩ = some (.ldr .W32 .W32 false .x9 (.Offset .sp 96)) := by decide +kernel
  have D96 : decoded ⟨96, by decide⟩ = some (.ldr .W32 .W32 false .x10 (.Offset .sp 128)) := by decide +kernel
  have N97 : (decoded ⟨97, by decide⟩).any noData = true := by decide +kernel
  have N98 : (decoded ⟨98, by decide⟩).any noData = true := by decide +kernel
  let a := readStack32 s .x9 96
  let b := readStack32 a .x10 128
  let c := compareWord b .x9 (b.readReg32 .x10)
  have A : a.pc = base + 384#64 := by
    simp [a, readStack32, State.advancePC, State.writeReg64, pc, BitVec.add_assoc]
  have B : b.pc = base + 388#64 := by
    simp [b, a, readStack32, State.advancePC, State.writeReg64, pc, BitVec.add_assoc]
  have C : c.pc = base + 392#64 := by
    simp [c, compareWord, State.advancePC, State.setPState, B, BitVec.add_assoc]
  change nativeRow (⟨95, by decide⟩, s) ++ (nativeRow (⟨96, by decide⟩, a) ++
    (nativeRow (⟨97, by decide⟩, b) ++ (nativeRow (⟨98, by decide⟩, c) ++ []))) = _
  rw [nativeNoData (⟨97, by decide⟩, b) N97, nativeNoData (⟨98, by decide⟩, c) N98]
  have sameSP : a.sp = s.sp := rfl
  simp only [nativeRow, D95, D96, Option.map_some, Option.getD_some, nativeAccess,
    Snappy.UncompressBlock.ARM64.instructionAccess, evalAddrMode, State.readReg64, MemWidth.bytes,
    List.cons_append, List.nil_append, List.append_nil, pc, A, B, C, sameSP, checksumTestTrace, fetchAt, readAt]
  rfl

private theorem checksumTestGrants {origin : Invocation} {s : State} (entry : Entry origin)
    (pc : s.pc = origin.code + 380#64) (sp : s.sp = (frameRegion origin).base) :
    NativeGrants origin (checksumTestRows s) := by
  intro event observed
  rw [checksumTestTraceActual pc] at observed
  have stackRead (offset : Nat) (fits : offset + 4 ≤ 144) : BorrowedAccess origin (readAt s.sp offset) := by
    refine .inr (.inl ?_)
    change (frameRegion origin).contains ⟨s.sp + BitVec.ofNat 64 offset, 4⟩
    rw [sp]
    exact frameWindow entry fits (by decide)
  simp only [checksumTestTrace, List.mem_cons, List.not_mem_nil, or_false] at observed
  rcases observed with h | h | h | h | h | h <;> subst event <;>
    (constructor
     · intro kind
       first | (apply stackRead; decide) | cases kind
     · intro kind
       cases kind)

private theorem chunkStoresCRC {origin : Invocation} {s : State} {offset : Nat} {chunk : ByteArray}
    (entry : Entry origin) (slice : ChecksumSlice origin s offset chunk) {earlier : List Access}
    (written : StoresChunk origin offset chunk earlier) :
    ∀ a, Snappy.Crc32c.ARM64.payloadByteOwned (checksumState origin.code s) a → StoresAt earlier a := by
  intro a payload
  obtain ⟨i, within, eq⟩ := payload
  have values := checksumArguments origin.code s
  have pointer : Snappy.Crc32c.ARM64.cursor (checksumState origin.code s) =
      origin.output + BitVec.ofNat 64 offset := by
    change (checksumState origin.code s).mem.read64 ((checksumState origin.code s).readReg64 .x0) = _
    rw [values.1, values.2.2.2.2, slice.address]
  rw [← (fromChecksumSlice entry slice).input.extent] at within
  rw [pointer, BitVec.add_assoc, ← BitVec.ofNat_add] at eq
  rw [eq]
  exact written i within

theorem checksumOwned {origin : Invocation} {s final : State} {offset : Nat} {chunk : ByteArray}
    {earlier trace : List Access} (entry : Entry origin) (slice : ChecksumSlice origin s offset chunk)
    (written : StoresChunk origin offset chunk earlier) (replay : ChecksumReplay origin s final chunk trace) :
    Owned origin earlier trace := by
  obtain ⟨leaf, events, setup, call, writable, tests, rfl⟩ := replay.existsCall
  have entryOwned := nativeGrantsOwned entry setup (NativeGrants.onlyFetch (checksumSetupPure s)) earlier
  have stepWritten : StoresChunk origin offset chunk (earlier ++ NativeTrace (checksumEntryRows s)) := by
    intro i within
    obtain ⟨w, found, kind, live⟩ := written i within
    exact ⟨w, List.mem_append_left _ found, kind, live⟩
  have readings : ∀ e ∈ events, ChecksumDataReads (checksumState origin.code s) e := by
    intro e member
    apply checksumScheduleReads (fromChecksumSlice entry slice).input
    rwa [← call.schedule]
  have through := checksumEventsOwned entry slice writable readings (chunkStoresCRC entry slice stepWritten)
  have pc : leaf.pc = origin.code + 380#64 := call.link.trans (checksumArguments origin.code s).2.2.1
  have sp : leaf.sp = (frameRegion origin).base :=
    call.sp.trans ((checksumArguments origin.code s).2.2.2.1.trans (liveFrameBase entry slice.frame))
  have last := nativeGrantsOwned entry tests (checksumTestGrants entry pc sp)
    ((earlier ++ NativeTrace (checksumEntryRows s)) ++ events.flatMap crcAccess)
  exact entryOwned.join (through.join last)

def checksumTrace (origin : Invocation) (offset : Nat) (chunk : ByteArray) : List Access :=
  let base := crcBase origin.code
  let stack := (frameRegion origin).base
  let read := origin.output + BitVec.ofNat 64 offset
  let events := Snappy.Crc32c.ARM64.entryEvents base stack (stack + 112#64) ++
    (Snappy.Crc32c.ARM64.loopEvents base stack read 0xffffffff#32 chunk.data.toList ++
      Snappy.Crc32c.ARM64.returnEvents base stack (stack + 96#64))
  sequentialFetch origin.code [92, 93, 94] ++ (events.flatMap crcAccess ++ checksumTestTrace origin.code stack)

theorem checksumTraceActual {origin : Invocation} {s final : State} {offset : Nat} {chunk : ByteArray}
    {trace : List Access} (entry : Entry origin) (slice : ChecksumSlice origin s offset chunk)
    (replay : ChecksumReplay origin s final chunk trace) : trace = checksumTrace origin offset chunk := by
  obtain ⟨leaf, events, setup, call, _, _, rfl⟩ := replay.existsCall
  have start := checkedSitesTrace setup (checksumSetupPure s)
  have pc : leaf.pc = origin.code + 380#64 := call.link.trans (checksumArguments origin.code s).2.2.1
  have values := checksumArguments origin.code s
  have sp : (checksumState origin.code s).sp = (frameRegion origin).base :=
    values.2.2.2.1.trans (liveFrameBase entry slice.frame)
  have descriptor : Snappy.Crc32c.ARM64.descriptor (checksumState origin.code s) = (frameRegion origin).base + 112#64 := by
    exact values.1.trans (congrArg (· + 112#64) (liveFrameBase entry slice.frame))
  have pointer : Snappy.Crc32c.ARM64.cursor (checksumState origin.code s) = origin.output + BitVec.ofNat 64 offset := by
    unfold Snappy.Crc32c.ARM64.cursor
    rw [values.2.2.2.2]
    change s.mem.read64 ((checksumState origin.code s).readReg64 .x0) = _
    rw [values.1, slice.address]
  have destination : Snappy.Crc32c.ARM64.output (checksumState origin.code s) = (frameRegion origin).base + 96#64 :=
    values.2.1.trans (congrArg (· + 96#64) (liveFrameBase entry slice.frame))
  rw [start, checksumTestTraceActual pc, call.sp, call.schedule, Snappy.Crc32c.ARM64.schedule, sp,
    descriptor, pointer, destination]
  rfl

theorem checksumTracePublic {l r : Invocation} (same : PublicEq l r) (offset : Nat) (chunk : ByteArray) :
    checksumTrace l offset chunk = checksumTrace r offset chunk := by
  simp only [checksumTrace, frameRegion, same.stack, same.code, same.output]

def countSchedule : List (Nat × List LocalAccess) := [(99, [⟨.read, 120, 8⟩]), (100, []), (101, [])]

set_option linter.unusedSimpArgs false in
theorem countTraceActual {base : Addr} {s : State}
    (replay : WrapperSteps base (countRows s) s (countDecoded base s)) :
    NativeTrace (countRows s) = localTrace base s.sp countSchedule := by
  have op : decoded ⟨99, by decide⟩ = some (.ldr .W64 .X64 false .x9 (.Offset .sp 120)) := by decide +kernel
  have pure100 : (decoded ⟨100, by decide⟩).any noData = true := by decide +kernel
  have pure101 : (decoded ⟨101, by decide⟩).any noData = true := by decide +kernel
  have no100 (cpu : State) : nativeData (⟨100, by decide⟩, cpu) = [] := by
    rw [nativeData, nativeNoData (⟨100, by decide⟩, cpu) pure100]
    rfl
  have no101 (cpu : State) : nativeData (⟨101, by decide⟩, cpu) = [] := by
    rw [nativeData, nativeNoData (⟨101, by decide⟩, cpu) pure101]
    rfl
  rw [indexedNativeTraceActual replay]
  simp only [indexedNativeTrace, countRows, List.flatMap_cons, List.flatMap_nil, no100, no101,
    nativeData, nativeRow, op, Option.map_some, Option.getD_some, nativeAccess,
    Snappy.UncompressBlock.ARM64.instructionAccess, evalAddrMode, State.readReg64, MemWidth.bytes,
    List.drop_succ_cons, List.drop_zero, List.cons_append, List.nil_append, List.append_nil,
    localTrace, countSchedule, LocalAccess.atStack, List.map_cons, List.map_nil, address]
  rfl

theorem countTraceOwned {origin : Invocation} {s : State} (entry : Entry origin) (frame : FrameReady origin s)
    (replay : WrapperSteps origin.code (countRows s) s (countDecoded origin.code s)) (earlier : List Access) :
    Owned origin earlier (NativeTrace (countRows s)) := by
  apply nativeGrantsOwned entry replay _ earlier
  apply localTraceGrants entry (liveFrameBase entry frame) (countTraceActual replay)
  intro site here access within
  simp only [countSchedule, List.mem_cons, List.not_mem_nil, or_false] at here
  rcases here with rfl | rfl | rfl <;>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at within
  subst access
  decide

end Snappy.FrameUncompress.ARM64

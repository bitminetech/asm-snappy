import SnappyProofs.FrameUncompress.X86_64PhaseScopes
import SnappyProofs.FrameUncompress.X86_64ChecksumBody
import SnappyProofs.Crc32c.X86_64Footprint

namespace Snappy.FrameUncompress.X86_64.Checksum

open X86
open Snappy.ReadLength.X86_64 (Access Region)
open Snappy.Crc32c.X86_64 (observed_grants startWord lengthWord)

structure Initialization (start : Invocation) (s : Cpu) (bytes : ByteArray) (past : List (List Access)) : Prop where
  input : start.place.outputBytes.contains (startWord s) bytes.size
  outputBytes : ∀ i < bytes.size, Written past (startWord s + BitVec.ofNat 64 i)
  descriptor : ∀ i < 16, Written past (start.place.frameStart + 24#64 + BitVec.ofNat 64 i)
  continuation : ∀ i < 8, Written past (start.place.frameStart + BitVec.ofNat 64 i)

set_option maxRecDepth 27000 in
set_option maxHeartbeats 15000000 in
theorem leafScope {start : Invocation} (entry : Entry start) {s : Cpu} {bytes : ByteArray}
    (ready : Ready start s bytes) {past : List (List Access)} (known : Initialization start s bytes past) :
    OwnsRows start.place past ((Snappy.Crc32c.X86_64.schedule s bytes).map checksumAccesses) := by
  have code : start.place.crcCode ∈ start.place.codeRegions := by simp [Placement.codeRegions]
  have table : start.place.crcTable ∈ start.place.borrowed := by simp [Placement.borrowed]
  have output : start.place.outputBytes ∈ start.place.mutable := by simp [Placement.mutable]
  have scratch : start.place.scratch ∈ start.place.mutable := by simp [Placement.mutable]
  have codeAll : start.place.crcCode.contains (crcBase start.place.code) 68 := ⟨Nat.le_refl _, Nat.le_refl _⟩
  have tableAll : start.place.crcTable.contains (crcBase start.place.code +
      BitVec.ofNat 64 Snappy.Crc32c.X86_64.tableOffset) 1024 := ⟨Nat.le_refl _, Nat.le_refl _⟩
  have stackAll : start.place.scratch.contains start.place.frameStart 8 := by
    simpa only [localSlot, BitVec.add_zero] using localOwned entry (offset := 0) (width := 8) (by decide) (by decide)
  have headerAll := localOwned entry (offset := 24) (width := 16) (by decide) (by decide)
  have crcGrant := localOwned entry (offset := 8) (width := 8) (by decide) (by decide)
  apply OwnsRows.uniform
  intro row present operation containsOp address byte
  obtain ⟨event, counted, rfl⟩ := List.mem_map.mp present
  have spatial := observed_grants (typedEntry entry ready) counted
  simp only [checksumAccesses, List.mem_cons, List.mem_append, List.mem_map] at containsOp
  rcases containsOp with (rfl | ⟨read, occurrence, rfl⟩) | ⟨write, occurrence, rfl⟩
  · have instruction := spatial.fetch address byte
    change Snappy.Crc32c.X86_64.Region s.rip 68 address at instruction
    rw [ready.pc] at instruction
    obtain ⟨i, within, rfl⟩ := instruction
    exact ⟨start.place.crcCode, code, laneInRegion (entry.codeValid code) codeAll within⟩
  · have readAt := spatial.reads read occurrence address byte
    rcases readAt with fromTable | fromHeader | fromPayload | fromStack
    · change Snappy.Crc32c.X86_64.Region (s.rip + BitVec.ofNat 64 Snappy.Crc32c.X86_64.tableOffset)
        1024 address at fromTable
      rw [ready.pc] at fromTable
      obtain ⟨i, within, rfl⟩ := fromTable
      exact Or.inl ⟨start.place.crcTable, table, laneInRegion (entry.borrowedValid table) tableAll within⟩
    · change Snappy.Crc32c.X86_64.Region s.regs.rdi 16 address at fromHeader
      rw [ready.descriptor] at fromHeader
      obtain ⟨i, within, rfl⟩ := fromHeader
      exact Or.inr (Or.inr ⟨.inl (laneInRegion (entry.mutableValid scratch) headerAll within), known.descriptor i within⟩)
    · change Snappy.Crc32c.X86_64.Region (startWord s) (lengthWord s).toNat address at fromPayload
      rw [← ready.length] at fromPayload
      obtain ⟨i, within, rfl⟩ := fromPayload
      exact Or.inr (Or.inr ⟨.inr (laneInRegion (entry.mutableValid output) known.input within), known.outputBytes i within⟩)
    · change Snappy.Crc32c.X86_64.Region s.regs.rsp 8 address at fromStack
      rw [ready.stack] at fromStack
      obtain ⟨i, within, rfl⟩ := fromStack
      exact Or.inr (Or.inr ⟨.inl (laneInRegion (entry.mutableValid scratch) stackAll within), known.continuation i within⟩)
  · have found := spatial.writes write occurrence address byte
    change Snappy.Crc32c.X86_64.Region s.regs.rsi 8 address at found
    rw [ready.output] at found
    obtain ⟨i, within, rfl⟩ := found
    exact ⟨start.place.scratch, scratch, laneInRegion (entry.mutableValid scratch) crcGrant within⟩

section

set_option maxHeartbeats 3000000

local macro "scope_checksum_row" : tactic =>
  `(tactic| (apply OwnsRows.step <;>
    try (intro access present; simp [fetchEvent] at present;
         (first | subst access | (rcases present with equal | equal <;> subst access)))))

set_option maxRecDepth 25000 in
theorem setupScope {start : Invocation} (entry : Entry start) (past : List (List Access)) :
    OwnsRows start.place past (setupEvents start.place) := by
  unfold setupEvents callEvent
  repeat' scope_checksum_row
  all_goals first
    | exact OwnsRows.empty
    | apply ownsWrapperFetchAt entry <;> decide
    | simpa only [BitVec.add_zero] using
        ownsLocalStore entry (offset := 0) (width := 8) (by decide) (by decide)

theorem continuationWritten (p : Placement) :
    LocalWordWritten p 0 (setupEvents p) := by
  apply storedLocal 417 5
  simp [setupEvents, callEvent]

theorem descriptorWritten {p : Placement} {past : List (List Access)}
    (pointer : LocalWordWritten p 24 past) (size : LocalWordWritten p 32 past) :
    ∀ i < 16, Written past (p.frameStart + 24#64 + BitVec.ofNat 64 i) := by
  intro i within
  by_cases low : i < 8
  · exact pointer _ ⟨i, low, rfl⟩
  · apply size
    refine ⟨i - 8, by change i - 8 < 8; omega, ?_⟩
    rw [BitVec.add_assoc, BitVec.add_assoc]
    congr 1
    have hi : i = 8 + (i - 8) := by omega
    have shift := congrArg (BitVec.ofNat 64) hi
    rw [BitVec.ofNat_add] at shift
    rw [shift]
    bv_omega

theorem localReadPrefix {p : Placement} {offset n : Nat} {past : List (List Access)}
    (known : LocalWordWritten p offset past) (fits : n ≤ 8) :
    ∀ a, AccessByte ⟨.read, p.frameStart + BitVec.ofNat 64 offset, n⟩ a → Written past a := by
  intro a ha
  obtain ⟨i, lane, rfl⟩ := ha
  exact known _ ⟨i, Nat.lt_of_lt_of_le lane fits, rfl⟩

set_option maxRecDepth 25000 in
theorem returnScope {start : Invocation} (entry : Entry start) (past : List (List Access))
    (ok : Bool) (actual : LocalWordWritten start.place 8 past) (expected : LocalWordWritten start.place 40 past)
    (size : LocalWordWritten start.place 32 past) :
    OwnsRows start.place past (checksumReturnEvents start.place ok) := by
  cases ok <;> simp only [checksumReturnEvents, Bool.false_eq_true, ite_false, ite_true, List.cons_append, List.nil_append]
  all_goals repeat' scope_checksum_row
  all_goals first
    | exact OwnsRows.empty
    | apply ownsWrapperFetchAt entry <;> decide
    | exact readStoredLocal entry (offset := 8) (width := 4) (by decide) (by decide) (localReadPrefix actual (by decide))
    | exact readStoredLocal entry (offset := 40) (width := 4) (by decide) (by decide)
        (fun a h => (localReadPrefix expected (by decide) a h).before)
    | exact readStoredLocal entry (offset := 32) (width := 8) (by decide) (by decide)
        (fun a h => (size a h).before.before.before)

theorem resultWritten (p : Placement) (base : Val) (bytes : ByteArray) :
    LocalWordWritten p 8
      ((Snappy.Crc32c.X86_64.entryEvents (crcBase p.code) p.frameStart (p.frameStart + 24#64) ++
        (Snappy.Crc32c.X86_64.loopEvents (crcBase p.code) p.frameStart base 0xffffffff#32 bytes.data.toList ++
          Snappy.Crc32c.X86_64.suffixEvents (crcBase p.code) p.frameStart (p.frameStart + 8#64))).map checksumAccesses) := by
  intro a lane
  have row := (List.mem_append_right
    (Snappy.Crc32c.X86_64.entryEvents (crcBase p.code) p.frameStart (p.frameStart + 24#64))
    (List.mem_append_right
      (Snappy.Crc32c.X86_64.loopEvents (crcBase p.code) p.frameStart base 0xffffffff#32 bytes.data.toList)
      (show Snappy.Crc32c.X86_64.siteEvent (crcBase p.code) p.frameStart 62 3 [] [⟨p.frameStart + 8#64, 8⟩] ∈
        Snappy.Crc32c.X86_64.suffixEvents (crcBase p.code) p.frameStart (p.frameStart + 8#64) by
        simp [Snappy.Crc32c.X86_64.suffixEvents])))
  apply writtenSameSpan (List.mem_map_of_mem row) _ lane
  simp [checksumAccesses, Snappy.Crc32c.X86_64.siteEvent]

set_option maxRecDepth 27000 in
set_option maxHeartbeats 14000000 in
theorem bodyScope {start : Invocation} (entry : Entry start) {s : Cpu} {base : Val} {bytes : ByteArray}
    (ready : Setup start s base bytes) (past : List (List Access)) (wanted : BitVec 32)
    (payload : ∀ i < bytes.size, Written past (base + BitVec.ofNat 64 i))
    (pointer : LocalWordWritten start.place 24 past)
    (size : LocalWordWritten start.place 32 past)
    (expected : LocalWordWritten start.place 40 past) :
    OwnsRows start.place past (bodyEvents start.place base bytes wanted) := by
  obtain ⟨a, _, admit, _, payloadBase, _⟩ := replaySetup entry ready
  let middle :=
    (Snappy.Crc32c.X86_64.entryEvents (crcBase start.place.code) start.place.frameStart (start.place.frameStart + 24#64) ++
      (Snappy.Crc32c.X86_64.loopEvents (crcBase start.place.code) start.place.frameStart base 0xffffffff#32 bytes.data.toList ++
        Snappy.Crc32c.X86_64.suffixEvents (crcBase start.place.code) start.place.frameStart (start.place.frameStart + 8#64))).map
      checksumAccesses
  have owned := leafScope entry admit (past := past ++ setupEvents start.place) {
    input := by rw [payloadBase]; exact ready.output
    outputBytes := fun i h => by rw [payloadBase]; exact (payload i h).before
    descriptor := descriptorWritten (pointer.extend _) (size.extend _)
    continuation := fun i h =>
      ((continuationWritten start.place) _ ⟨i, h, by simp⟩).after }
  rw [Snappy.Crc32c.X86_64.schedule, admit.pc, admit.stack, admit.descriptor, admit.output, payloadBase] at owned
  change OwnsRows start.place (past ++ setupEvents start.place) middle at owned
  have initial := (setupScope entry past).append owned
  have actual : LocalWordWritten start.place 8 ((past ++ setupEvents start.place) ++ middle) :=
    fun a h => (resultWritten start.place base bytes a h).after
  have finish := returnScope entry _ (decide (wanted = (EthLib.Networking.Snappy.maskedCrc bytes).toBitVec))
    actual ((expected.extend _).extend _) ((size.extend _).extend _)
  unfold bodyEvents
  have scheduled : OwnsRows start.place (past ++ (setupEvents start.place ++ middle))
      (checksumReturnEvents start.place (decide (wanted = (EthLib.Networking.Snappy.maskedCrc bytes).toBitVec))) := by
    simpa only [List.append_assoc] using finish
  simpa only [List.append_assoc] using initial.append scheduled

end

end Snappy.FrameUncompress.X86_64.Checksum

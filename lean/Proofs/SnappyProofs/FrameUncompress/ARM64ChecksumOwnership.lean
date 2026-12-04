import SnappyProofs.FrameUncompress.ARM64Ownership
import SnappyProofs.FrameUncompress.ARM64ChecksumGrants

namespace Snappy.FrameUncompress.ARM64

open Arm64
open Snappy.ReadLength.ARM64 (containsOffset)
open Snappy.UncompressBlock.ARM64 (Access StoresAt)
open Snappy.Crc32c.ARM64 (Event EventWithin Within tableByte descriptorByte payloadByteOwned)

set_option maxRecDepth 24000
set_option maxHeartbeats 7300000

def ChecksumDataReads (cpu : State) (event : Event) : Prop :=
  ∀ r ∈ event.reads, Within (fun a => tableByte cpu a ∨ descriptorByte cpu a ∨ payloadByteOwned cpu a) r

private theorem ownCRCEvent {origin : Invocation} {s : State} {offset : Nat} {chunk : ByteArray}
    (entry : Entry origin) (checks : ChecksumSlice origin s offset chunk)
    {earlier : List Access} {event : Event}
    (owned : EventWithin (checksumState origin.code s) event)
    (dataReads : ChecksumDataReads (checksumState origin.code s) event)
    (written : ∀ a, Snappy.Crc32c.ARM64.payloadByteOwned (checksumState origin.code s) a → StoresAt earlier a)
    {access : Access} (recorded : access ∈ crcAccess event) :
    OwnsEvent origin earlier access := by
  let live := checksumState origin.code s
  intro a there
  have sp := liveFrameBase entry checks.frame
  obtain ⟨input, output, _, _, memory⟩ := checksumArguments origin.code s
  simp only [crcAccess, List.mem_cons, List.mem_append, List.mem_map] at recorded
  rcases recorded with rfl | ⟨r, inReads, rfl⟩ | ⟨w, inWrites, rfl⟩
  · obtain ⟨i, range, bound⟩ := owned.code a there
    change i < 80 at range
    change a = crcBase origin.code + BitVec.ofNat 64 i at bound
    refine ⟨checksumRegion origin, by simp [codeRegions], ?_⟩
    rw [bound]
    exact containsOffset (entry.valid _ (by simp [codeRegions])) (i := i) (width := 1)
      (by change i + 1 ≤ 80; omega) (by decide)
  · rcases dataReads r inReads a there with table | descriptor | payload
    · obtain ⟨i, range, bound⟩ := table
      change i < 1024 at range
      change a = (tableRegion origin).base + BitVec.ofNat 64 i at bound
      refine .inl ⟨tableRegion origin, by simp [borrowedRegions], ?_⟩
      rw [bound]
      exact containsOffset (entry.valid _ (by simp [borrowedRegions])) (i := i) (width := 1)
        (by change i + 1 ≤ 1024; omega) (by decide)
    · obtain ⟨i, range, bound⟩ := descriptor
      change i < 16 at range
      change a = live.readReg64 .x0 + BitVec.ofNat 64 i at bound
      rw [input, sp, BitVec.add_assoc, ← BitVec.ofNat_add] at bound
      exact .inr (.inl (bound ▸ frameWindow entry (offset := 112 + i) (n := 1) (by omega) (by decide)))
    · have prior := storesAtEarlier.mp (written a payload)
      obtain ⟨i, range, eq⟩ := payload
      have ptr : Snappy.Crc32c.ARM64.cursor live = origin.output + BitVec.ofNat 64 offset := by
        change live.mem.read64 (live.readReg64 .x0) = _
        rw [input, memory, checks.address]
      have extent : (Snappy.Crc32c.ARM64.count live).toNat = chunk.size :=
        (fromChecksumSlice entry checks).input.extent.symm
      rw [extent] at range
      rw [ptr, BitVec.add_assoc, ← BitVec.ofNat_add] at eq
      have fits := checks.bounds
      have atOutput := containsOffset (entry.valid (outputRegion origin) (by simp [mutableRegions]))
        (i := offset + i) (width := 1) (by omega) (by decide)
      exact .inr (.inr (.inr ⟨eq ▸ atOutput, prior⟩))
  · obtain ⟨i, range, bound⟩ := owned.writes w inWrites a there
    change i < 8 at range
    change a = live.readReg64 .x1 + BitVec.ofNat 64 i at bound
    rw [output, sp, BitVec.add_assoc, ← BitVec.ofNat_add] at bound
    exact ⟨frameRegion origin, by simp [mutableRegions],
      bound ▸ frameWindow entry (offset := 96 + i) (n := 1) (by omega) (by decide)⟩

private theorem allOwned {origin : Invocation} {earlier events : List Access}
    (each : ∀ event ∈ events, OwnsEvent origin earlier event) : Owned origin earlier events := by
  induction events generalizing earlier with
  | nil => exact .stop _
  | cons event rest ih =>
    refine .step (each event (by simp)) (ih ?_)
    intro next member
    have base := each next (by simp [member])
    intro a touched
    have prior := base a touched
    cases kind : next.kind <;> rw [kind] at prior
    case read =>
      rcases prior with input | frame | capacity | ⟨out, w, location, write, lanes⟩
      · exact .inl input
      · exact .inr (.inl frame)
      · exact .inr (.inr (.inl capacity))
      · exact .inr (.inr (.inr ⟨out, w, List.mem_append_left _ location, write, lanes⟩))
    all_goals exact prior

theorem checksumEventsOwned {origin : Invocation} {s : State} {offset : Nat} {chunk : ByteArray}
    (entry : Entry origin) (checks : ChecksumSlice origin s offset chunk)
    {earlier : List Access} {events : List Event}
    (owned : ∀ event ∈ events, EventWithin (checksumState origin.code s) event)
    (reads : ∀ event ∈ events, ChecksumDataReads (checksumState origin.code s) event)
    (written : ∀ a, Snappy.Crc32c.ARM64.payloadByteOwned (checksumState origin.code s) a → StoresAt earlier a) :
    Owned origin earlier (events.flatMap crcAccess) := by
  apply allOwned
  intro event inside
  obtain ⟨step, member, logged⟩ := List.mem_flatMap.mp inside
  exact ownCRCEvent entry checks (owned step member) (reads step member) written logged

end Snappy.FrameUncompress.ARM64

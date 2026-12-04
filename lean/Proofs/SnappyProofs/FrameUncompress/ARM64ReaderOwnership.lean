import SnappyProofs.FrameUncompress.ARM64Ownership
import SnappyProofs.FrameUncompress.ARM64ReaderSlice

namespace Snappy.FrameUncompress.ARM64

open Arm64
open Snappy.ReadLength.ARM64 (containsOffset CallState Event accessesWithin)
open Snappy.UncompressBlock.ARM64 (Access)

set_option maxRecDepth 24000
set_option maxHeartbeats 6800000

private theorem readerOwnEvent {origin : Invocation} {s : State} {position : Nat}
    (entry : Entry origin) (slice : ReaderSlice origin s position) {event : Event}
    (owned : accessesWithin (readerInvocation origin.code s
      (readChunkBytes origin position (s.readReg64 .x14).toNat)).call [event])
    {access : Access} (inTrace : access ∈ readerAccess event) (earlier : List Access) :
    OwnsEvent origin earlier access := by
  let bytes := readChunkBytes origin position (s.readReg64 .x14).toNat
  let p := (readerInvocation origin.code s bytes).call
  obtain ⟨fetch, reads, writes⟩ := owned event (by simp)
  have len := dataSliceSize slice.holds
  have sp := liveFrameBase entry slice.frame
  have stackOwned {a : Addr} {offset : Nat} (localEnd : offset + 16 ≤ 144)
      (inside : (⟨s.sp + BitVec.ofNat 64 offset, 16⟩ : Snappy.ReadLength.ARM64.Region).contains ⟨a, 1⟩) :
      StackByte origin a := by
    rw [sp] at inside
    exact sliceContains (by
      change (frameRegion origin).base.toNat + 144 < 2 ^ 64
      rw [initialFrameNat entry]
      have room := entry.spRoom
      have finite := origin.stack.isLt
      omega) localEnd inside
  simp only [readerAccess, List.mem_cons, List.mem_append, List.mem_map] at inTrace
  rcases inTrace with rfl | ⟨r, observed, rfl⟩ | ⟨w, observed, rfl⟩
  · intro a lane
    exact ⟨readerRegion origin, by simp [codeRegions],
      touchesContained (entry.valid _ (by simp [codeRegions])) fetch lane⟩
  · intro a lane
    rcases reads r observed with slot | payload
    · change (⟨s.sp + 96#64, 16⟩ : Snappy.ReadLength.ARM64.Region).contains r at slot
      have point : (⟨s.sp + 96#64, 16⟩ : Snappy.ReadLength.ARM64.Region).contains ⟨a, 1⟩ := by
        apply touchesContained (access := ⟨.read, r.base, r.bytes⟩) _ slot lane
        have frame := entry.valid (frameRegion origin) (by simp [mutableRegions])
        have split : (s.sp + 96#64).toNat = s.sp.toNat + 96 := by
          have endMem : s.sp.toNat + 144 ≤ 2 ^ 64 := sp ▸ frame
          rw [BitVec.toNat_add]
          change (s.sp.toNat + 96) % (2 ^ 64) = _
          rw [Nat.mod_eq_of_lt (by omega)]
        change (s.sp + 96#64).toNat + 16 ≤ 2 ^ 64
        rw [split]
        have endMem : s.sp.toNat + 144 ≤ 2 ^ 64 := sp ▸ frame
        omega
      exact .inr (.inl (stackOwned (offset := 96) (by decide) point))
    · have onInput := sliceEnd entry.dataEnd slice.holds
      have inside : (Snappy.FrameUncompress.ARM64.slice (dataRegion origin) position
          (s.readReg64 .x14).toNat).contains r := by
        change p.input.contains r at payload
        have same : p.input = Snappy.FrameUncompress.ARM64.slice (dataRegion origin) position (s.readReg64 .x14).toNat := by
          change (⟨s.readReg64 .x12, bytes.length⟩ : Snappy.ReadLength.ARM64.Region) = _
          rw [slice.address, len]
          rfl
        rwa [← same]
      have regionRead := sliceContains entry.dataEnd slice.holds inside
      exact .inl ⟨dataRegion origin, by simp [borrowedRegions],
        touchesContained (entry.valid _ (by simp [borrowedRegions])) regionRead lane⟩
  · intro a lane
    have selected := writes w observed
    have frame := entry.valid (frameRegion origin) (by simp [mutableRegions])
    have endMem : s.sp.toNat + 144 ≤ 2 ^ 64 := sp ▸ frame
    have valid : (⟨s.sp + 112#64, 16⟩ : Snappy.ReadLength.ARM64.Region).valid := by
      unfold Snappy.ReadLength.ARM64.Region.valid
      change (s.sp + 112#64).toNat + 16 ≤ 2 ^ 64
      rw [BitVec.toNat_add]
      change (s.sp.toNat + 112) % (2 ^ 64) + 16 ≤ 2 ^ 64
      rw [Nat.mod_eq_of_lt (by omega)]
      omega
    have atOutput : (⟨s.sp + 112#64, 16⟩ : Snappy.ReadLength.ARM64.Region).contains w := selected
    exact ⟨frameRegion origin, by simp [mutableRegions],
      stackOwned (offset := 112) (by decide) (touchesContained (access := ⟨.write, w.base, w.bytes⟩) valid atOutput lane)⟩

theorem readerEventsOwned {origin : Invocation} {s : State} {position : Nat}
    (entry : Entry origin) (slice : ReaderSlice origin s position)
    {events : List Event} (owns : accessesWithin (readerInvocation origin.code s
      (readChunkBytes origin position (s.readReg64 .x14).toNat)).call events) (earlier : List Access) :
    Owned origin earlier (events.flatMap readerAccess) := by
  have all (access : Access) (logged : access ∈ events.flatMap readerAccess) (prior : List Access) :
      OwnsEvent origin prior access := by
    obtain ⟨e, member, observed⟩ := List.mem_flatMap.mp logged
    exact readerOwnEvent entry slice (fun event one => by
      obtain rfl := List.mem_singleton.mp one
      exact owns _ member) observed prior
  generalize events.flatMap readerAccess = trace at all ⊢
  induction trace generalizing earlier with
  | nil => exact .stop _
  | cons first rest ih =>
    exact .step (all first (by simp) earlier) (ih _ (fun op occurs => all op (List.mem_cons_of_mem _ occurs)))

end Snappy.FrameUncompress.ARM64

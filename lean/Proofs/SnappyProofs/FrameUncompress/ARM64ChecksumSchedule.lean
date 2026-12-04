import SnappyProofs.FrameUncompress.ARM64ChecksumOwnership

namespace Snappy.FrameUncompress.ARM64

open Arm64
open Snappy.Crc32c.ARM64

set_option maxRecDepth 22000
set_option maxHeartbeats 6200000

private theorem crcWithin {begin address : Addr} {outer offset width : Nat}
    (fits : offset + width ≤ outer)
    (inside : Snappy.Crc32c.ARM64.Region (begin + BitVec.ofNat 64 offset) width address) :
    Snappy.Crc32c.ARM64.Region begin outer address := by
  obtain ⟨i, small, whereAt⟩ := inside
  refine ⟨offset + i, by omega, ?_⟩
  rw [whereAt, BitVec.ofNat_add, BitVec.add_assoc]

private theorem readInputSchedule {s : State} {sp : Addr} {i : Nat} {e : Event} {index : BitVec 8}
    (valid : i < (count s).toNat)
    (member : e ∈ bodyEvents s.pc sp (cursor s + BitVec.ofNat 64 i) index) : ChecksumDataReads s e := by
  simp only [bodyEvents, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals intro read observed a inside
  all_goals simp only [site, List.not_mem_nil, List.mem_singleton] at observed
  · subst read
    exact .inr (.inr (crcWithin (width := 1) (by omega) inside))
  · subst read
    have shift : index.setWidth 64 <<< 2 = BitVec.ofNat 64 (4 * index.toNat) := by
      apply BitVec.eq_of_toNat_eq
      simp [BitVec.toNat_setWidth_of_le (by decide : 8 ≤ 64), Nat.shiftLeft_eq, Nat.mul_comm]
    change Snappy.Crc32c.ARM64.Region
      (s.pc + BitVec.ofNat 64 tableOffset + (index.setWidth 64 <<< 2)) 4 a at inside
    rw [shift] at inside
    exact .inl (crcWithin (by have h := index.isLt; omega) inside)

private theorem readsLoop {s : State} {sp : Addr} {i : Nat} {bytes : List UInt8}
    {acc : BitVec 32} {e : Event} (fits : i + bytes.length ≤ (count s).toNat)
    (member : e ∈ loopEvents s.pc sp (cursor s + BitVec.ofNat 64 i) acc bytes) : ChecksumDataReads s e := by
  induction bytes generalizing i acc with
  | nil =>
    simp only [loopEvents, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl <;> intro access seen <;> cases seen
  | cons byte rest ih =>
    simp only [loopEvents, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with ((rfl | rfl) | during) | last
    · intro access seen
      cases seen
    · intro access seen
      cases seen
    · exact readInputSchedule (by simp only [List.length_cons] at fits; omega) during
    · apply ih (i := i + 1) (acc := SnappyProofs.Crc32c.linkedTableStep acc byte)
      · simp only [List.length_cons] at fits
        omega
      · rw [BitVec.ofNat_add, ← BitVec.add_assoc]
        exact last

theorem checksumScheduleReads {s : State} {bytes : ByteArray} {event : Event}
    (entry : CallInput s bytes) (member : event ∈ schedule s bytes) : ChecksumDataReads s event := by
  simp only [schedule, List.mem_append] at member
  rcases member with start | loop | final
  · simp only [entryEvents, List.mem_cons, List.not_mem_nil, or_false] at start
    rcases start with rfl | rfl | rfl | rfl
    all_goals intro access observed a touched
    all_goals simp only [site, List.mem_cons, List.not_mem_nil, or_false] at observed
    rcases observed with rfl | rfl
    · exact .inr (.inl (crcWithin (offset := 0) (width := 8) (by decide)
        (by simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using touched)))
    · exact .inr (.inl (crcWithin (offset := 8) (width := 8) (by decide) touched))
  · apply readsLoop (i := 0) (sp := s.sp) (acc := 0xffffffff#32)
    · simp only [Nat.zero_add]
      exact Nat.le_of_eq entry.extent
    · simpa only [BitVec.add_zero] using loop
  · simp only [returnEvents, List.mem_cons, List.not_mem_nil, or_false] at final
    rcases final with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> intro access seen <;> cases seen

end Snappy.FrameUncompress.ARM64

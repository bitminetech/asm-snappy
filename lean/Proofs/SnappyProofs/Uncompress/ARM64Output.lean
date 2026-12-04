import SnappyProofs.Uncompress.ARM64Finish

namespace Snappy.Uncompress.ARM64

open Arm64
open Snappy.UncompressBlock.ARM64 (ByteView)
open Snappy.GetUncompressedLength.ARM64 (StackSaved StackReadable disjointOffsets)
open SnappyProofs.ARM64Memory

def PublishedMemory (s : Invocation) (source : Memory) (declared : Nat) : Memory :=
  (source.write64 (s.outputBase + 8#64) 24).write64 (s.outputBase + 16#64) (BitVec.ofNat 64 declared)

theorem output_unequal {s : Invocation} (entry : Entry s) {i j : Nat}
    (ii : i < s.capacity) (jj : j < s.capacity) (different : i ≠ j) :
    s.outputBase + BitVec.ofNat 64 i ≠ s.outputBase + BitVec.ofNat 64 j := by
  intro equal
  have raw := (BitVec.add_right_inj s.outputBase).mp equal
  have nums := congrArg BitVec.toNat raw
  have limit := entry.outputNoWrap
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i < 2^64),
    Nat.mod_eq_of_lt (by omega : j < 2^64)] at nums
  exact different nums

private theorem header_payload_apart {s : Invocation} (entry : Entry s) {declared : Nat}
    (capacity : 24 + declared ≤ s.capacity) {offset j : Nat} (header : offset + 8 ≤ 24)
    (inside : j < declared) (lane : Nat) (hi : lane < 8) :
    s.outputBase + 24#64 + BitVec.ofNat 64 j ≠
      s.outputBase + BitVec.ofNat 64 offset + BitVec.ofNat 64 lane := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, BitVec.add_assoc, ← BitVec.ofNat_add]
  exact output_unequal entry (by omega) (by omega) (by omega)

theorem payload_published {s : Invocation} {body : State} {bytes : ByteArray} {declared : Nat}
    (entry : Entry s) (capacity : 24 + declared ≤ s.capacity) (extent : bytes.size = declared)
    (payload : ByteView body.mem (s.outputBase + 24#64) bytes) :
    ByteView (PublishedMemory s body.mem declared) (s.outputBase + 24#64) bytes := by
  intro i hi
  have bound : i < declared := extent ▸ hi
  let address := s.outputBase + 24#64 + BitVec.ofNat 64 i
  have first := write64_cells_outside body.mem (s.outputBase + 8#64) address 24
    (header_payload_apart entry capacity (offset := 8) (by decide) bound)
  have second := write64_cells_outside (body.mem.write64 (s.outputBase + 8#64) 24)
    (s.outputBase + 16#64) address (BitVec.ofNat 64 declared)
    (header_payload_apart entry capacity (offset := 16) (by decide) bound)
  exact (show (PublishedMemory s body.mem declared).read8 address = body.mem.read8 address from by
    simp only [PublishedMemory, Memory.read8, second.trans first]).trans (payload i hi)

private theorem output_word_in_grant {s : Invocation} (entry : Entry s) {declared : Nat}
    (capacity : 24 + declared ≤ s.capacity) {off : Nat} (fits : off + 8 ≤ 24) {i : Nat} (inside : i < 8) :
    ByteIn (outputRegion s) (s.outputBase + BitVec.ofNat 64 off + BitVec.ofNat 64 i) := by
  refine ⟨off + i, ?_, ?_⟩
  · change off + i < s.outputExtent
    have physical := entry.capacityFits
    omega
  · rw [BitVec.ofNat_add, BitVec.add_assoc]
    rfl

theorem publish_keeps_saved {s : Invocation} {source : Memory} {declared : Nat}
    (entry : Entry s) (capacity : 24 + declared ≤ s.capacity) (stored : StackSaved s.cpu source) :
    StackSaved s.cpu (PublishedMemory s source declared) := by
  have separate (offset : Nat) (fits : offset + 8 ≤ 24) (old lane : Nat) (ho : old < 96) (hl : lane < 8) :
      (frameRegion s).base + BitVec.ofNat 64 old ≠
        (s.outputBase + BitVec.ofNat 64 offset) + BitVec.ofNat 64 lane := by
    intro eq
    have out := output_word_in_grant entry capacity fits hl
    have stack : ByteIn (frameRegion s) ((frameRegion s).base + BitVec.ofNat 64 old) := ⟨old, by change old < 128; omega, rfl⟩
    exact bytes_disjoint (entry.valid _ (by simp)) (entry.valid _ (by simp))
      (entry.stackSeparate _ (by simp)) stack (eq ▸ out)
  have first := stored.writeOutput (s.outputBase + 8#64) 24 (fun old ho lane hl => separate 8 (by decide) old lane ho hl)
  exact first.writeOutput (s.outputBase + 16#64) (BitVec.ofNat 64 declared)
    (fun old ho lane hl => separate 16 (by decide) old lane ho hl)

theorem publish_keeps_reads {s : Invocation} {source : Memory} {declared : Nat}
    (readable : StackReadable source frame) : StackReadable (PublishedMemory s source declared) frame := by
  intro offset within
  exact write64_keeps_readable _ _ _ _ _
    (write64_keeps_readable _ _ _ _ _ (readable offset within))

theorem publish_keeps_other_cells {s : Invocation} {source : Memory} {declared : Nat} {address : Addr}
    (entry : Entry s) (capacity : 24 + declared ≤ s.capacity) (outside : ¬ ByteIn (outputRegion s) address) :
    (PublishedMemory s source declared).cells address = source.cells address := by
  have kept (m : Memory) (offset : Nat) (fits : offset + 8 ≤ 24) (value : Addr) :
      (m.write64 (s.outputBase + BitVec.ofNat 64 offset) value).cells address = m.cells address := by
    apply write64_cells_outside
    intro i within same
    exact outside (same ▸ output_word_in_grant entry capacity fits within)
  exact (kept _ 16 (by decide) _).trans (kept _ 8 (by decide) _)

theorem decoder_keeps_capacity {s : Invocation} {state finish : State} {declared used : Nat}
    (entry : Entry s) (returned : BlockReturn s state finish declared used) :
    finish.mem.read64 s.outputBase = s.cpu.mem.read64 s.outputBase := by
  let initial := calledBlock s.cpu.pc state
  have original := (decoder_changes returned.before).outside_word (other := outputRegion s) (offset := 0)
    (entry.valid _ (by simp)) (entry.valid _ (by simp)) (entry.stackSeparate _ (by simp))
    (by exact entry.physicalOutputAtLeastWord)
  refine (read64_eq_of_cells finish.mem initial.mem s.outputBase ?_).trans (by simpa [outputRegion] using original)
  intro lane within
  apply returned.answer.2.2.1
  rintro ⟨offset, hi, same⟩
  rw [returned.layout.outSize] at hi
  rw [returned.layout.outBase, BitVec.add_assoc, ← BitVec.ofNat_add] at same
  have fits := returned.before.capacity
  exact output_unequal entry (by omega) (by omega) (by omega) same

theorem published_keeps_capacity {s : Invocation} {source : Memory} {declared : Nat}
    (entry : Entry s) (capacity : 24 + declared ≤ s.capacity) :
    (PublishedMemory s source declared).read64 s.outputBase = source.read64 s.outputBase := by
  have stable (m : Memory) (offset : Nat) (low : 8 ≤ offset) (hi : offset + 8 ≤ 24) (word : Addr) :
      (m.write64 (s.outputBase + BitVec.ofNat 64 offset) word).read64 s.outputBase = m.read64 s.outputBase := by
    apply write64_read64_outside
    intro i ii j jj
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact output_unequal entry (by omega) (by omega) (by omega)
  exact (stable _ 16 (by decide) (by decide) _).trans (stable _ 8 (by decide) (by decide) _)

end Snappy.Uncompress.ARM64

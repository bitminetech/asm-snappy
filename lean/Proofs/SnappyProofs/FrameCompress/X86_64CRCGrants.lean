import SnappyProofs.FrameCompress.X86_64FixedGrants
import SnappyProofs.Crc32c.X86_64Footprint

namespace Snappy.FrameCompress.X86_64

open X86
open Snappy.CompressBlock.X86_64 (Extent ContainsByte)
open Snappy.ReadLength.X86_64 (Access AccessKind)

def ChecksumSeed (s : Invocation) (address : Val) : Prop :=
  (slice s.place.stack 64 16).contains address ∨ (slice s.place.stack 56 8).contains address

theorem descriptor_address (s : Invocation) :
    s.place.localBase = (slice s.place.stack 64 16).base := by
  simp [Placement.localBase, slice, Placement.stack]
  bv_omega

theorem link_address (s : Invocation) :
    s.place.localBase - 8#64 = (slice s.place.stack 56 8).base := by
  simp [Placement.localBase, slice, Placement.stack]
  bv_omega

theorem grant_crc {s : Invocation} {position width : Nat} (started : ChecksumEntry s position width)
    {known : Val → Prop} (seed : ∀ a, ChecksumSeed s a → known a) :
    Grants s known ((crcSchedule s.place position (chunkBytes s position width)).map checksumAccesses) := by
  obtain ⟨ready, call, pc, stack, descriptor, output, source, length, subspan⟩ := started.callee
  have trace : Snappy.Crc32c.X86_64.schedule ready (chunkBytes s position width) =
      crcSchedule s.place position (chunkBytes s position width) := by
    unfold Snappy.Crc32c.X86_64.schedule crcSchedule
    rw [pc, stack, descriptor, output, source]
  rw [← trace]
  apply grants_fixed
  intro row occurs event seen address lane
  obtain ⟨c, actual, rfl⟩ := List.mem_map.mp occurs
  have space := Snappy.Crc32c.X86_64.observed_grants call actual
  simp only [checksumAccesses, List.mem_cons, List.mem_append] at seen
  rcases seen with (rfl | read) | written
  · have inside := space.fetch address lane
    change ContainsByte ready.rip 68 address at inside
    rw [pc] at inside
    exact ⟨s.place.checksum, by simp [Placement.codeRegions], inside⟩
  · obtain ⟨a, inRead, rfl⟩ := List.mem_map.mp read
    have inside := space.reads a inRead address lane
    rcases inside with table | desc | payload | link
    · change ContainsByte (ready.rip + BitVec.ofNat 64 Snappy.Crc32c.X86_64.tableOffset) 1024 address at table
      rw [pc] at table
      have tableAddress : crcBase s.place.code + BitVec.ofNat 64 Snappy.Crc32c.X86_64.tableOffset =
          s.place.table.base := by
        unfold crcBase Snappy.Crc32c.X86_64.tableOffset Placement.table
        bv_omega
      rw [tableAddress] at table
      exact .inl (.inr (.inr (.inl table)))
    · change ContainsByte ready.regs.rdi 16 address at desc
      rw [descriptor, descriptor_address] at desc
      exact .inr ⟨.inl (slice_contains (by change 64 + 16 ≤ 152; decide) desc), seed _ (.inl desc)⟩
    · change ContainsByte (Snappy.Crc32c.X86_64.startWord ready)
        (Snappy.Crc32c.X86_64.lengthWord ready).toNat address at payload
      rw [source, length] at payload
      exact .inl (.inr (.inl (slice_contains subspan payload)))
    · change ContainsByte ready.regs.rsp 8 address at link
      rw [stack, link_address] at link
      exact .inr ⟨.inl (slice_contains (by change 56 + 8 ≤ 152; decide) link), seed _ (.inr link)⟩
  · obtain ⟨a, inWrite, rfl⟩ := List.mem_map.mp written
    have within := space.writes a inWrite address lane
    change ContainsByte ready.regs.rsi 8 address at within
    rw [output] at within
    exact write_stack (s := s) (known := known) (localOffset := 16) (by decide) address within

end Snappy.FrameCompress.X86_64

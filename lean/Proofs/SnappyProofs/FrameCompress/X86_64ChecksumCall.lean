import SnappyProofs.FrameCompress.X86_64ChecksumArgs
import SnappyProofs.Crc32c.X86_64Call
import SnappyProofs.Crc32c.X86_64Memory
import SnappyProofs.CompressBlock.X86_64StackMemory

namespace Snappy.FrameCompress.X86_64
open X86
open Snappy.CompressBlock.X86_64 (ContainsByte read_saved_word word_write_frame preserve_read_outside_writeN)

namespace Checksum
open Snappy.Crc32c.X86_64 (Payload CallInput CallResult SeparateOutput)

private theorem word_slots (sp : Val) {low high : Nat} (apart : low + 8 ≤ high ∨ high + 8 ≤ low)
    (lo : low ≤ 32) (hi : high ≤ 32) :
    ∀ i < 8, ¬ContainsByte (sp + BitVec.ofNat 64 low - 8#64) 8
      (sp + BitVec.ofNat 64 high - 8#64 + BitVec.ofNat 64 i) := by
  intro i fits
  rintro ⟨j, bound, eq⟩
  have same : BitVec.ofNat 64 high + BitVec.ofNat 64 i =
      BitVec.ofNat 64 low + BitVec.ofNat 64 j := by bv_omega
  rw [BitVec.ofNat_add_ofNat, BitVec.ofNat_add_ofNat] at same
  have numbers := congrArg BitVec.toNat same
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : high + i < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : low + j < 2 ^ 64)] at numbers
  omega

private theorem away_from_word (sp : Val) {low high : Nat}
    (apart : low + 8 ≤ high ∨ high + 8 ≤ low) (lo : low ≤ 32) (hi : high ≤ 32) :
    ∀ i < 8, ¬ContainsByte (sp - 8#64 + BitVec.ofNat 64 low) 8
      (sp - 8#64 + BitVec.ofNat 64 high + BitVec.ofNat 64 i) := by
  intro i fits
  have a : sp - 8#64 + BitVec.ofNat 64 low = sp + BitVec.ofNat 64 low - 8#64 := by bv_omega
  have b : sp - 8#64 + BitVec.ofNat 64 high = sp + BitVec.ofNat 64 high - 8#64 := by bv_omega
  rw [a, b]
  exact word_slots sp apart lo hi i fits

theorem source_word {base : Val} {s ready : Cpu} (layout : ChecksumArgs base s ready) :
    Snappy.Crc32c.X86_64.startWord ready = s.regs.rbx + s.regs.r15 := by
  unfold Snappy.Crc32c.X86_64.startWord
  rw [layout.descriptor, layout.memory, descriptorWords]
  have first := away_from_word s.regs.rsp (low := 0) (high := 8) (by decide) (by decide) (by decide)
  have second := away_from_word s.regs.rsp (low := 16) (high := 8) (by decide) (by decide) (by decide)
  have address : s.regs.rsp - 8#64 + 8#64 = s.regs.rsp := by bv_omega
  have nextAddress : s.regs.rsp - 8#64 + 16#64 = s.regs.rsp + 8#64 := by bv_omega
  change (∀ i < 8, ¬ContainsByte (s.regs.rsp - 8#64 + 0#64) 8
    (s.regs.rsp - 8#64 + 8#64 + BitVec.ofNat 64 i)) at first
  change (∀ i < 8, ¬ContainsByte (s.regs.rsp - 8#64 + 16#64) 8
    (s.regs.rsp - 8#64 + 8#64 + BitVec.ofNat 64 i)) at second
  simp only [BitVec.add_zero, address] at first
  simp only [address, nextAddress] at second
  rw [word_write_frame first, word_write_frame second, read_saved_word]

theorem count_word {base : Val} {s ready : Cpu} (layout : ChecksumArgs base s ready) :
    Snappy.Crc32c.X86_64.lengthWord ready = s.regs.rax := by
  unfold Snappy.Crc32c.X86_64.lengthWord
  rw [layout.descriptor, layout.memory, descriptorWords]
  have first := away_from_word s.regs.rsp (low := 0) (high := 16) (by decide) (by decide) (by decide)
  have address : s.regs.rsp - 8#64 + 16#64 = s.regs.rsp + 8#64 := by bv_omega
  change (∀ i < 8, ¬ContainsByte (s.regs.rsp - 8#64 + 0#64) 8
    (s.regs.rsp - 8#64 + 16#64 + BitVec.ofNat 64 i)) at first
  simp only [BitVec.add_zero, address] at first
  rw [word_write_frame first, read_saved_word]

theorem link_word {base : Val} {s ready : Cpu} (layout : ChecksumArgs base s ready) :
    Snappy.Crc32c.X86_64.returnAddress ready = base + 169#64 := by
  unfold Snappy.Crc32c.X86_64.returnAddress
  rw [layout.stack, layout.memory, read_saved_word]

private theorem Payload.congr_memory {before after : Mem} {start : Val} {bytes : List UInt8}
    (input : Payload before start bytes)
    (same : ∀ i < bytes.length, after.read (start + BitVec.ofNat 64 i) = before.read (start + BitVec.ofNat 64 i)) :
    Payload after start bytes := by
  induction bytes generalizing start with
  | nil => trivial
  | cons byte bytes ih =>
    refine ⟨?_, ih input.2 ?_⟩
    · have first := same 0 (by simp)
      change after.read (start + 0#64) = before.read (start + 0#64) at first
      rw [BitVec.add_zero] at first
      exact first.trans input.1
    · intro i hi
      have tick : start + 1#64 + BitVec.ofNat 64 i = start + BitVec.ofNat 64 (1 + i) := by
        rw [← BitVec.ofNat_add_ofNat, BitVec.add_assoc]
      rw [tick]
      exact same (1 + i) (by simp; omega)

structure Available (base : Val) (s : Cpu) (bytes : ByteArray) : Prop where
  code : Snappy.Crc32c.X86_64.ImageLoaded (crcBase base) s.mem
  codeApart : ∀ output ∈ [s.regs.rsp, s.regs.rsp + 8#64, s.regs.rsp - 8#64, s.regs.rsp + 16#64],
    SeparateOutput output (crcBase base) 68
  tableApart : ∀ output ∈ [s.regs.rsp, s.regs.rsp + 8#64, s.regs.rsp - 8#64, s.regs.rsp + 16#64],
    SeparateOutput output (crcBase base + BitVec.ofNat 64 Snappy.Crc32c.X86_64.tableOffset) 1024
  payload : Payload s.mem (s.regs.rbx + s.regs.r15) bytes.data.toList
  preservesInput : ∀ i < bytes.size, ∀ output ∈ [s.regs.rsp, s.regs.rsp + 8#64, s.regs.rsp - 8#64],
    ¬ContainsByte output 8 (s.regs.rbx + s.regs.r15 + BitVec.ofNat 64 i)
  extent : s.regs.rax.toNat = bytes.size
  bounded : (s.regs.rbx + s.regs.r15).toNat + bytes.size < 2 ^ 64
  repeatTarget : canonical (crcBase base + 22#64) = true
  exitTarget : canonical (crcBase base + 52#64) = true
  continuation : canonical (base + 169#64) = true

theorem input {base : Val} {s ready : Cpu} {bytes : ByteArray}
    (args : ChecksumArgs base s ready) (available : Available base s bytes) : CallInput ready bytes := by
  have loaded : Snappy.Crc32c.X86_64.ImageLoaded (crcBase base) ready.mem := by
    rw [args.memory, descriptorWords]
    apply Snappy.Crc32c.X86_64.image_after_store
    · apply Snappy.Crc32c.X86_64.image_after_store
      · exact Snappy.Crc32c.X86_64.image_after_store available.code
          (available.codeApart _ (by simp)) (available.tableApart _ (by simp))
      · exact available.codeApart _ (by simp)
      · exact available.tableApart _ (by simp)
    · exact available.codeApart _ (by simp)
    · exact available.tableApart _ (by simp)
  refine ⟨args.pc ▸ loaded, args.live, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [args.pc]; exact available.repeatTarget
  · rw [args.pc]; exact available.exitTarget
  · rw [link_word args]; exact available.continuation
  · rw [count_word args, available.extent]
  · rw [source_word args]; exact available.bounded
  · rw [source_word args]
    apply Payload.congr_memory available.payload
    intro i fits
    have iFit : i < bytes.size := by simpa only [Array.length_toList, ByteArray.size_data] using fits
    rw [args.memory, descriptorWords]
    let atByte := s.regs.rbx + s.regs.r15 + BitVec.ofNat 64 i
    have first := available.preservesInput i iFit s.regs.rsp (by simp)
    have length := available.preservesInput i iFit (s.regs.rsp + 8#64) (by simp)
    have result := available.preservesInput i iFit (s.regs.rsp - 8#64) (by simp)
    change (((s.mem.writeSize .q s.regs.rsp (s.regs.rbx + s.regs.r15)).writeSize .q
      (s.regs.rsp + 8#64) s.regs.rax).writeN (s.regs.rsp - 8#64) (base + 169#64) 8).read atByte = s.mem.read atByte
    rw [preserve_read_outside_writeN _ _ _ _ _ result]
    change ((s.mem.writeSize .q s.regs.rsp (s.regs.rbx + s.regs.r15)).writeN
      (s.regs.rsp + 8#64) s.regs.rax 8).read atByte = s.mem.read atByte
    rw [preserve_read_outside_writeN _ _ _ _ _ length]
    exact preserve_read_outside_writeN _ _ _ _ _ first
  · rw [args.output, args.pc]; exact available.codeApart _ (by simp)
  · rw [args.output, args.pc]; exact available.tableApart _ (by simp)
  · rw [args.output, args.stack]
    rintro addr ⟨i, hi, rfl⟩
    have outside := away_from_word s.regs.rsp (low := 24) (high := 0) (by decide) (by decide) (by decide) i hi
    change ¬ContainsByte (s.regs.rsp - 8#64 + 24#64) 8
      (s.regs.rsp - 8#64 + 0#64 + BitVec.ofNat 64 i) at outside
    have dest : s.regs.rsp - 8#64 + 24#64 = s.regs.rsp + 16#64 := by bv_omega
    change ¬ContainsByte _ _ _
    simpa only [dest, BitVec.add_zero] using outside

theorem invoke {base : Val} {s ready : Cpu} {bytes : ByteArray}
    (args : ChecksumArgs base s ready) (available : Available base s bytes) :
    ∃ returned events, CallResult ready returned bytes events ∧ returned.rip = base + 169#64 ∧
      returned.regs.rsp = s.regs.rsp := by
  obtain ⟨returned, events, checked⟩ := Snappy.Crc32c.X86_64.call (input args available)
  refine ⟨returned, events, checked, checked.pc.trans (link_word args), ?_⟩
  rw [checked.stack, args.stack]
  bv_omega

end Checksum
end Snappy.FrameCompress.X86_64

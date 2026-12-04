import SnappyProofs.FrameCompress.X86_64PreambleCall
import SnappyProofs.FrameCompress.X86_64ChecksumCall
import SnappyProofs.FrameCompress.X86_64ChunkGate

namespace Snappy.FrameCompress.X86_64

open X86
open Snappy.CompressBlock.X86_64 (Extent ContainsByte read_saved_word word_write_frame
  preserve_read_outside_writeN)
open Snappy.ReadLength.X86_64 (Access)

structure BeforeChecksum (s : Invocation) (cpu : Cpu) (start count : Nat) : Prop where
  pc : cpu.rip = s.place.code + 143#64
  live : cpu.ms = none
  stack : cpu.regs.rsp = s.place.localBase
  source : cpu.regs.rbx = s.place.source
  position : cpu.regs.r15 = BitVec.ofNat 64 start
  length : cpu.regs.rax.toNat = count
  scratch : cpu.regs.r13 = s.place.scratch
  wrapper : ImageLoaded s.place.code cpu.mem
  crc : Snappy.Crc32c.X86_64.ImageLoaded (crcBase s.place.code) cpu.mem
  encoder : Snappy.CompressBlock.X86_64.ImageLoaded (blockBase s.place.code) cpu.mem
  sourceBytes : ∀ i b, s.place.input.toList[i]? = some b →
    cpu.mem.read (s.place.source + BitVec.ofNat 64 i) = b.toBitVec
  chunkBound : count ≤ 65536
  inputBound : start + count ≤ s.place.input.size
  scratchBound : 109272 ≤ s.place.scratchCapacity

def checksumSlots (p : Placement) : List Val :=
  [p.localBase, p.localBase + 8#64, p.localBase - 8#64, p.localBase + 16#64]

theorem checksum_slot_inside {p : Placement} {word address : Val}
    (slot : word ∈ checksumSlots p) (hit : ContainsByte word 8 address) : p.stack.contains address := by
  have covers {off : Nat} (fits : off + 8 ≤ 152)
      (eq : word = p.stack.base + BitVec.ofNat 64 off) : p.stack.contains address := by
    have touch : (slice p.stack off 8).contains address := by
      rw [eq] at hit
      exact hit
    exact slice_contains (by exact fits) touch
  have x0 (sp : Val) : sp - 88#64 = sp - 152#64 + 64#64 := by bv_omega
  have x8 (sp : Val) : sp - 88#64 + 8#64 = sp - 152#64 + 72#64 := by bv_omega
  have xm (sp : Val) : sp - 88#64 - 8#64 = sp - 152#64 + 56#64 := by bv_omega
  have x16 (sp : Val) : sp - 88#64 + 16#64 = sp - 152#64 + 80#64 := by bv_omega
  unfold checksumSlots at slot
  simp only [List.mem_cons, List.not_mem_nil, or_false] at slot
  rcases slot with h | h | h | h
  · exact covers (off := 64) (by decide) (h.trans (x0 p.entryStack))
  · exact covers (off := 72) (by decide) (h.trans (x8 p.entryStack))
  · exact covers (off := 56) (by decide) (h.trans (xm p.entryStack))
  · exact covers (off := 80) (by decide) (h.trans (x16 p.entryStack))

private theorem crcList {m : Mem} {src : Val} {bytes : List UInt8}
    (all : ∀ i b, bytes[i]? = some b → m.read (src + BitVec.ofNat 64 i) = b.toBitVec) :
    Snappy.Crc32c.X86_64.Payload m src bytes := by
  induction bytes generalizing src with
  | nil => trivial
  | cons first rest ih =>
    refine ⟨?_, ih ?_⟩
    · have h := all 0 first rfl
      change m.read (src + 0#64) = _ at h
      rwa [BitVec.add_zero] at h
    · intro i b hit
      change m.read (src + BitVec.ofNat 64 1 + BitVec.ofNat 64 i) = _
      rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat]
      apply all (1 + i) b
      rw [Nat.add_comm 1 i]
      exact hit

private theorem checksum_chunk_byte {s : Invocation} {cpu : Cpu} {start count index : Nat}
    {byte : UInt8} (before : BeforeChecksum s cpu start count)
    (member : (chunkBytes s start count).toList[index]? = some byte) :
    cpu.mem.read (cpu.regs.rbx + cpu.regs.r15 + BitVec.ofNat 64 index) = byte.toBitVec := by
  rw [EthLib.Base.toList_eq_data_toList] at member
  rw [chunkBytes, List.toList_data_toByteArray] at member
  have inRange := List.getElem?_eq_some_iff.mp member
  obtain ⟨inside, equals⟩ := inRange
  have ix : index < (s.place.input.toList.drop start).length :=
    Nat.lt_of_lt_of_le inside (by rw [List.length_take]; exact Nat.min_le_right ..)
  have value : s.place.input.toList[start + index]? = some byte := by
    have fits : start + index < s.place.input.toList.length := by simp only [List.length_drop] at ix; omega
    rw [List.getElem?_eq_getElem fits]
    rw [List.getElem_take, List.getElem_drop] at equals
    rw [equals]
  rw [before.source, before.position, BitVec.add_assoc, BitVec.ofNat_add_ofNat]
  exact before.sourceBytes _ _ value

theorem BeforeChecksum.available {s : Invocation} {cpu : Cpu} {start count : Nat}
    (entry : Entry s) (before : BeforeChecksum s cpu start count) :
    Checksum.Available s.place.code cpu (chunkBytes s start count) := by
  have length := chunk_size before.inputBound
  refine ⟨before.crc, ?_, ?_, ?_, ?_, before.length.trans length.symm, ?_, ?_, ?_, ?_⟩
  · intro output h a code hit
    apply entry.separatedStack s.place.checksum (by simp [Placement.borrowed, Placement.codeRegions]) a _ code
    exact checksum_slot_inside (by simpa [checksumSlots, before.stack] using h) hit
  · intro output h a data hit
    apply entry.separatedStack s.place.table (by simp [Placement.borrowed]) a _ _
    · exact checksum_slot_inside (by simpa [checksumSlots, before.stack] using h) hit
    · obtain ⟨i, hi, same⟩ := data
      refine ⟨i, hi, ?_⟩
      change a = s.place.code + 1048#64 + BitVec.ofNat 64 i
      rw [same]
      have offset (code : Val) : crcBase code + BitVec.ofNat 64 Snappy.Crc32c.X86_64.tableOffset = code + 1048#64 := by
        unfold crcBase Snappy.Crc32c.X86_64.tableOffset
        bv_omega
      rw [offset]
  · apply crcList
    intro i b member
    apply checksum_chunk_byte before
    rw [EthLib.Base.toList_eq_data_toList]
    exact member
  · intro i hi output h hit
    have slot : output ∈ checksumSlots s.place := by
      simp only [before.stack, List.mem_cons, List.not_mem_nil, or_false] at h
      simp only [checksumSlots, List.mem_cons, List.not_mem_nil, or_false]
      rcases h with a | a | a <;> simp [a]
    have workspace := checksum_slot_inside slot hit
    have source : s.place.payload.contains (cpu.regs.rbx + cpu.regs.r15 + BitVec.ofNat 64 i) := by
      rw [length] at hi
      rw [before.source, before.position, BitVec.add_assoc, BitVec.ofNat_add_ofNat]
      refine ⟨start + i, ?_, rfl⟩
      change start + i < s.place.input.size
      have := before.inputBound
      omega
    exact entry.separatedStack s.place.payload (by simp [Placement.borrowed]) _ workspace source
  · rw [length, before.source, before.position]
    have range := entry.mapped s.place.payload (by simp [Placement.borrowed])
    change s.place.source.toNat + s.place.input.size ≤ 2 ^ 47 at range
    have inside := before.inputBound
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : start < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : s.place.source.toNat + start < 2 ^ 64)]
    omega
  · exact entry.code_target (region := s.place.checksum) (by simp [Placement.codeRegions]) (i := 22) (by change 22 < 68; decide)
  · exact entry.code_target (region := s.place.checksum) (by simp [Placement.codeRegions]) (i := 52) (by change 52 < 68; decide)
  · exact entry.code_target (region := s.place.wrapper) (by simp [Placement.codeRegions]) (i := 169) (by change 169 < 478; decide)

end Snappy.FrameCompress.X86_64

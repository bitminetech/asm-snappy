import SnappyProofs.FrameCompress.X86_64IterationCore

namespace Snappy.FrameCompress.X86_64
open X86
open Snappy.ReadLength.X86_64 (Access)
open Snappy.CompressBlock.X86_64 (ContainsByte Extent WriteSpan)

theorem CellsOutside.enlarge {before after : Mem} {small large : Val → Prop}
    (same : CellsOutside before after small) (contains : ∀ a, small a → large a) :
    CellsOutside before after large := fun a apart => same a (fun hit => apart (contains a hit))

private theorem smallStack {s : Invocation} {off bytes : Nat} (fits : off + bytes ≤ 104)
    {a : Val} (hit : (slice s.place.stack off bytes).contains a) : workRegion s a := by
  right
  obtain ⟨i, hi, atByte⟩ := hit
  change i < bytes at hi
  refine ⟨off + i, by change _ < 104; omega, ?_⟩
  change a = s.place.stack.base + BitVec.ofNat 64 0 + BitVec.ofNat 64 (off + i)
  change a = s.place.stack.base + BitVec.ofNat 64 off + BitVec.ofNat 64 i at atByte
  simpa only [show BitVec.ofNat 64 0 = 0#64 by decide, BitVec.add_zero, BitVec.add_assoc,
    BitVec.ofNat_add_ofNat] using atByte

private theorem checksum_locals {s : Invocation} {cpu : Cpu} (sp : cpu.regs.rsp = s.place.localBase)
    {a : Val} :
    (ContainsByte cpu.regs.rsp 8 a → workRegion s a) ∧
    (ContainsByte (cpu.regs.rsp + 8#64) 8 a → workRegion s a) ∧
    (ContainsByte (cpu.regs.rsp - 8#64) 8 a → workRegion s a) ∧
    (ContainsByte (cpu.regs.rsp + 16#64) 8 a → workRegion s a) := by
  have at0 (x : Val) : x - 88#64 = x - 152#64 + 64#64 := by bv_omega
  have at8 (x : Val) : x - 88#64 + 8#64 = x - 152#64 + 72#64 := by bv_omega
  have atLink (x : Val) : x - 88#64 - 8#64 = x - 152#64 + 56#64 := by bv_omega
  have at16 (x : Val) : x - 88#64 + 16#64 = x - 152#64 + 80#64 := by bv_omega
  rw [sp, Placement.localBase, at8, atLink, at16]
  constructor
  · rw [at0]
    exact fun hit => smallStack (s := s) (off := 64) (bytes := 8) (by decide) hit
  · refine ⟨?_, ?_, ?_⟩
    · exact fun hit => smallStack (s := s) (off := 72) (bytes := 8) (by decide) hit
    · exact fun hit => smallStack (s := s) (off := 56) (bytes := 8) (by decide) hit
    · exact fun hit => smallStack (s := s) (off := 80) (bytes := 8) (by decide) hit

theorem ChecksumPhase.smallFrame {s : Invocation} {cpu crc : Cpu} {position count : Nat}
    {head : List (List Access)} {middle : List Observation}
    (start : BeforeChecksum s cpu position count) (phase : ChecksumPhase s cpu crc position count head middle) :
    CellsOutside cpu.mem crc.mem (workRegion s) := by
  rw [phase.exactMemory, checksummedMemory]
  exact (((CellsOutside.store (width := .q) (value := cpu.regs.rbx + cpu.regs.r15)
      (fun a => (checksum_locals (a := a) start.stack).1)).trans
    (CellsOutside.store (width := .q) (value := cpu.regs.rax)
      (fun a => (checksum_locals (a := a) start.stack).2.1))).trans
    (CellsOutside.store (width := .q) (value := s.place.code + 169#64)
      (fun a => (checksum_locals (a := a) start.stack).2.2.1))).trans
    (CellsOutside.store (width := .q) (value := checksumWord (chunkBytes s position count))
      (fun a => (checksum_locals (a := a) start.stack).2.2.2))

theorem PreambleResult.smallFrame {s : Invocation} {crc prep : Cpu} {position count : Nat}
    (printed : PreambleResult s crc prep position count) : CellsOutside crc.mem prep.mem (workRegion s) := by
  intro a separate
  apply printed.written.outside
  intro hit
  have small := Snappy.FrameCompress.preamble_size count printed.ready.chunkBound
  have capacity := printed.ready.scratchBound
  have fit : 32776 + (Snappy.FrameCompress.preamble count).length ≤ s.place.workspace.width := by
    change _ ≤ max s.place.scratchCapacity 8
    omega
  have here : (slice s.place.workspace 32776 (Snappy.FrameCompress.preamble count).length).contains a := hit
  exact separate (.inl (slice_contains fit here))

theorem EncodePhase.smallFrame {s : Invocation} {prep ready finish : Cpu} {position count : Nat}
    {result : ByteArray} {events : List Observation}
    (encoded : EncodePhase s prep ready finish position count result events)
    (live : prep.regs.rsp = s.place.localBase) :
    CellsOutside prep.mem finish.mem (workRegion s) := by
  apply CellsOutside.trans
  · apply (encoded.args.frame live).enlarge
    intro a belongs
    rcases belongs with h | h
    · exact smallStack (by decide) h
    · exact smallStack (by decide) h
  · apply (encoded.compressed.frame encoded.layout).enlarge
    intro a belongs
    rcases belongs with h | h | h
    · exact Or.inl h
    · exact smallStack (by decide) h
    · exact smallStack (by decide) h

theorem IterationDone.borrowed {s : Invocation} (entry : Entry s) {cursor size : Nat}
    (area : Extent) (borrowed : area ∈ s.place.borrowed)
    (range : cursor + size ≤ s.place.outputCapacity) (a : Val) (inside : area.contains a) :
    ¬workRegion s a ∧ ¬ContainsByte (targetAt s cursor) size a := by
  constructor
  · rintro (work | stack)
    · exact entry.separatedScratch area (by exact List.mem_append_left _ borrowed) a work inside
    · exact entry.separatedStack area (by exact List.mem_append_left _ borrowed) a
        (slice_contains (by change _ ≤ 152; decide) stack) inside
  · intro output
    have here : (slice s.place.output cursor size).contains a := output
    have fit : cursor + size ≤ s.place.output.width := by
      change _ ≤ max s.place.outputCapacity 8
      omega
    exact entry.separatedTarget area borrowed a (slice_contains fit here) inside

end Snappy.FrameCompress.X86_64

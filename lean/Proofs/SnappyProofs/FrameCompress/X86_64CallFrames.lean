import SnappyProofs.FrameCompress.X86_64EncodePhase

namespace Snappy.FrameCompress.X86_64
open X86
open Snappy.CompressBlock.X86_64 (Extent ContainsByte stackPrivate tableExtent cursorExtent
  preserve_read_outside_writeN)

private theorem q_slot (s : Invocation) (offset : Nat) :
    s.place.localBase + BitVec.ofNat 64 offset = (slice s.place.stack (64 + offset) 8).base := by
  have baseEq : s.place.localBase = (slice s.place.stack 64 8).base := (local_slice (s := s)).symm
  rw [baseEq]
  simp only [slice, BitVec.add_assoc, BitVec.ofNat_add_ofNat]

theorem EncoderArgs.frame {s : Invocation} {before ready : Cpu}
    (args : EncoderArgs s.place.code before ready) (stack : before.regs.rsp = s.place.localBase) :
    CellsOutside before.mem ready.mem (fun a =>
      (slice s.place.stack 88 8).contains a ∨ (slice s.place.stack 56 8).contains a) := by
  have cursor : before.regs.rsp + 24#64 = (slice s.place.stack 88 8).base := by rw [stack]; exact q_slot s 24
  have link : before.regs.rsp - 8#64 = (slice s.place.stack 56 8).base := by
    rw [stack]
    change s.place.entryStack - 88#64 - 8#64 = s.place.entryStack - 152#64 + 56#64
    bv_omega
  rw [args.mem, cursor, link]
  exact (CellsOutside.store (width := .q) (value := before.regs.rdi) (fun _ h => Or.inl h)).trans
    (CellsOutside.store (width := .q) (fun _ h => Or.inr h))

theorem EncodedBlock.frame {s : Invocation} {ready finish : Cpu} {position count preamble : Nat}
    {bytes : ByteArray} {events : List Observation} (layout : EncoderLayout s ready position count preamble)
    (run : EncodedBlock s ready finish position count preamble bytes events) :
    CellsOutside ready.mem finish.mem (fun address =>
      s.place.workspace.contains address ∨
      (slice s.place.stack 0 56).contains address ∨ (slice s.place.stack 88 8).contains address) := by
  intro a outside
  have bound : bytes.size ≤ SnappyReference.blockBound count := by
    have h := run.encoding.1
    rwa [chunk_size layout.inputBound] at h
  apply run.unchanged
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [layout.output]
    intro hit
    have whereAt : (slice s.place.workspace (32776 + preamble) bytes.size).contains a := hit
    exact outside (.inl (slice_contains (Nat.le_trans (Nat.add_le_add_left bound _) (output_fits layout)) whereAt))
  · rw [layout.table_slice]
    exact fun hit => outside (.inl (slice_contains (table_fits layout) hit))
  · rw [layout.cursor_slice]
    exact fun hit => outside (.inr (.inr hit))
  · intro hit
    have stackByte : (Snappy.CompressBlock.X86_64.stackExtent ready).contains a := hit
    rw [layout.stack_slice] at stackByte
    exact outside (.inr (.inl stackByte))

theorem EncodePhase.keeps_slot {s : Invocation} {before ready finish : Cpu} {position count : Nat}
    {bytes : ByteArray} {events : List Observation}
    (entry : Entry s) (encoded : EncodePhase s before ready finish position count bytes events)
    (sp : before.regs.rsp = s.place.localBase) (offset : Nat) (inSlot : offset = 8 ∨ offset = 16) :
    ∀ i < 8, finish.mem.read (s.place.localBase + BitVec.ofNat 64 offset + BitVec.ofNat 64 i) =
      before.mem.read (s.place.localBase + BitVec.ofNat 64 offset + BitVec.ofNat 64 i) := by
  intro i width
  let a := s.place.localBase + BitVec.ofNat 64 offset + BitVec.ofNat 64 i
  have user := entry.mapped s.place.stack (by simp)
  have slot : (slice s.place.stack (64 + offset) 8).contains a := by
    refine ⟨i, width, ?_⟩
    dsimp only [a]
    rw [q_slot]
  have low : 64 + offset + 8 ≤ 88 := by rcases inSlot with h | h <;> omega
  have room : 64 + offset + 8 ≤ 152 := by omega
  have apartLower : ¬(slice s.place.stack 0 56).contains a :=
    fun hit => slice_disjoint room user (by omega : 0 + 56 ≤ 64 + offset) _ hit slot
  have apartReturn : ¬(slice s.place.stack 56 8).contains a :=
    fun hit => slice_disjoint room user (by omega : 56 + 8 ≤ 64 + offset) _ hit slot
  have apartCursor : ¬(slice s.place.stack 88 8).contains a :=
    slice_disjoint (by change 88 + 8 ≤ 152; decide) user low a slot
  have apartWorkspace : ¬s.place.workspace.contains a :=
    entry.separatedStack s.place.workspace (by simp) _ (slice_contains room slot)
  exact (encoded.compressed.frame encoded.layout a (by
    rintro (h | h | h)
    · exact apartWorkspace h
    · exact apartLower h
    · exact apartCursor h)).trans
      (encoded.args.frame sp a (by rintro (h | h); exact apartCursor h; exact apartReturn h))

end Snappy.FrameCompress.X86_64

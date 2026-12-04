import SnappyProofs.FrameCompress.X86_64PreambleCall
import SnappyProofs.FrameCompress.X86_64ImagePreservation

namespace Snappy.FrameCompress.X86_64

open X86
open Snappy.CompressBlock.X86_64 (Extent ContainsByte WriteSpan spanBytes spanBytes_append spanBytes_eq_of_reads
  OutsideCallWrites stackPrivate tableExtent cursorExtent preserve_read_outside_writeN)
open Snappy.ReadLength.X86_64 (Access)

theorem EncodedBlock.globalFrame {s : Invocation} {ready finish : Cpu} {start count preamble : Nat}
    {encoded : ByteArray} {events : List Observation}
    (layout : EncoderLayout s ready start count preamble)
    (block : EncodedBlock s ready finish start count preamble encoded events) :
    CellsOutside ready.mem finish.mem (fun a => s.place.workspace.contains a ∨ s.place.stack.contains a) := by
  intro a away
  have bounds : encoded.size ≤ SnappyReference.blockBound count := by
    have h := block.encoding.1
    rwa [chunk_size layout.inputBound] at h
  have output : ∀ loc, ContainsByte (s.place.scratch + BitVec.ofNat 64 (32776 + preamble)) encoded.size loc →
      s.place.workspace.contains loc := by
    intro loc hit
    have inner : (slice s.place.workspace (32776 + preamble) encoded.size).contains loc := hit
    exact slice_contains (Nat.le_trans (Nat.add_le_add_left bounds _) (output_fits layout)) inner
  apply block.unchanged
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [layout.output]
    exact fun hit => away (.inl (output a hit))
  · rw [layout.table_slice]
    exact fun hit => away (.inl (slice_contains (table_fits layout) hit))
  · rw [layout.cursor_slice]
    exact fun hit => away (.inr (slice_contains (by change 88 + 8 ≤ 152; decide) hit))
  · intro hit
    have inner : (Snappy.CompressBlock.X86_64.stackExtent ready).contains a := hit
    rw [layout.stack_slice] at inner
    exact away (.inr (slice_contains (by change 0 + 56 ≤ 152; decide) inner))

theorem EncodedBlock.preamble_preserved {s : Invocation} {ready finish : Cpu} {start count preamble : Nat}
    {encoded : ByteArray} {events : List Observation}
    (entry : Entry s) (layout : EncoderLayout s ready start count preamble)
    (block : EncodedBlock s ready finish start count preamble encoded events) :
    spanBytes finish.mem (preambleAt s.place) preamble = spanBytes ready.mem (preambleAt s.place) preamble := by
  apply spanBytes_eq_of_reads
  intro i hi
  have atHead : (slice s.place.workspace 32776 preamble).contains
      (preambleAt s.place + BitVec.ofNat 64 i) := ⟨i, hi, rfl⟩
  have work := entry.mapped s.place.workspace (by simp)
  have headFits : 32776 + preamble ≤ s.place.workspace.width := by
    have := output_fits layout
    omega
  have awayStack : ¬s.place.stack.contains (preambleAt s.place + BitVec.ofNat 64 i) :=
    fun hit => entry.separatedStack s.place.workspace (by simp) _ hit (slice_contains headFits atHead)
  have max : encoded.size ≤ SnappyReference.blockBound count := by
    have h := block.encoding.1
    rwa [chunk_size layout.inputBound] at h
  apply block.unchanged
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [layout.output]
    exact slice_disjoint (Nat.le_trans (Nat.add_le_add_left max _) (output_fits layout)) work (by omega) _ atHead
  · rw [layout.table_slice]
    exact fun hit => slice_disjoint headFits work (by decide : 8 + 32768 ≤ 32776)
      _ hit atHead
  · rw [layout.cursor_slice]
    exact fun hit => awayStack (slice_contains (by change 88 + 8 ≤ 152; decide) hit)
  · intro hit
    have inner : (Snappy.CompressBlock.X86_64.stackExtent ready).contains _ := hit
    rw [layout.stack_slice] at inner
    exact awayStack (slice_contains (by change 0 + 56 ≤ 152; decide) inner)

theorem EncoderArgs.preamble_before_call {s : Invocation} {before ready : Cpu} {count : Nat}
    (entry : Entry s) (stack : before.regs.rsp = s.place.localBase)
    (enough : 109272 ≤ s.place.scratchCapacity) (small : count ≤ 3)
    (args : EncoderArgs s.place.code before ready) :
    spanBytes ready.mem (preambleAt s.place) count = spanBytes before.mem (preambleAt s.place) count := by
  apply spanBytes_eq_of_reads
  intro i hi
  let point := preambleAt s.place + BitVec.ofNat 64 i
  have hit : (slice s.place.workspace 32776 count).contains point := ⟨i, hi, rfl⟩
  have inside : s.place.workspace.contains point := slice_contains (by
    change 32776 + count ≤ max s.place.scratchCapacity 8
    omega) hit
  have away := entry.separatedStack s.place.workspace (by simp) point
  have cursorAddress : before.regs.rsp + 24#64 = (slice s.place.stack 88 8).base := by
    rw [stack]
    change s.place.entryStack - 88#64 + 24#64 = s.place.entryStack - 152#64 + 88#64
    bv_omega
  have linkAddress : before.regs.rsp - 8#64 = (slice s.place.stack 56 8).base := by
    rw [stack]
    change s.place.entryStack - 88#64 - 8#64 = s.place.entryStack - 152#64 + 56#64
    bv_omega
  change ready.mem.read point = before.mem.read point
  rw [args.mem, cursorAddress, linkAddress]
  change ((before.mem.writeN _ _ 8).writeN _ _ 8).read point = _
  have noLink : ¬ContainsByte (slice s.place.stack 56 8).base 8 point :=
    fun hit => away (slice_contains (by change 56 + 8 ≤ 152; decide) hit) inside
  have noCursor : ¬ContainsByte (slice s.place.stack 88 8).base 8 point :=
    fun hit => away (slice_contains (by change 88 + 8 ≤ 152; decide) hit) inside
  rw [preserve_read_outside_writeN _ _ _ _ 8 noLink, preserve_read_outside_writeN _ _ _ _ 8 noCursor]

structure EncodePhase (s : Invocation) (preambleState ready finish : Cpu) (start count : Nat)
    (encoded : ByteArray) (trace : List Observation) : Prop where
  layout : EncoderLayout s ready start count (Snappy.FrameCompress.preamble count).length
  args : EncoderArgs s.place.code preambleState ready
  compressed : EncodedBlock s ready finish start count (Snappy.FrameCompress.preamble count).length encoded trace
  keptPreamble : spanBytes finish.mem (preambleAt s.place) (Snappy.FrameCompress.preamble count).length =
    spanBytes preambleState.mem (preambleAt s.place) (Snappy.FrameCompress.preamble count).length

theorem replay_encode_phase {s : Invocation} {before s0 : Cpu} {start count : Nat}
    (entry : Entry s) (preamble : PreambleResult s before s0 start count) :
    ∃ ready finish encoded trace, LocalPath s.place.code s0 ready (encoderCallTrace s.place.code s.place.localBase) ∧
      LinkedPath s.place.code ready finish trace ∧ EncodePhase s s0 ready finish start count encoded trace := by
  have enter : canonical (blockBase s.place.code) = true := by
    have h := entry.code_target (region := s.place.encoder)
      (by simp [Placement.codeRegions]) (i := 0) (by change 0 < 864; decide)
    simpa [Placement.encoder] using h
  have away : ∀ i < 478, ¬ContainsByte (s0.regs.rsp + 24#64) 8 (s.place.code + BitVec.ofNat 64 i) := by
    intro i hi caught
    have addr : s0.regs.rsp + 24#64 = (slice s.place.stack 88 8).base := by
      rw [preamble.ready.sp]
      change s.place.entryStack - 88#64 + 24#64 = s.place.entryStack - 152#64 + 88#64
      bv_omega
    rw [addr] at caught
    have touch : (slice s.place.stack 88 8).contains _ := caught
    exact entry.separatedStack s.place.wrapper (by simp [Placement.borrowed, Placement.codeRegions]) _
      (slice_contains (by change 88 + 8 ≤ 152; decide) touch) ⟨i, hi, rfl⟩
  obtain ⟨ready, call, args⟩ := replay_encoder_args preamble.image preamble.pc preamble.live enter away
  obtain ⟨layout, input⟩ := args.layout entry preamble.ready
  obtain ⟨finish, encoded, trace, linked, result⟩ := layout.invoke entry input
  have size := Snappy.FrameCompress.preamble_size count preamble.ready.chunkBound
  rw [preamble.ready.sp] at call
  exact ⟨ready, finish, encoded, trace, call, linked,
    ⟨layout, args, result, (result.preamble_preserved entry layout).trans
      (args.preamble_before_call entry preamble.ready.sp preamble.ready.scratchBound size)⟩⟩

end Snappy.FrameCompress.X86_64

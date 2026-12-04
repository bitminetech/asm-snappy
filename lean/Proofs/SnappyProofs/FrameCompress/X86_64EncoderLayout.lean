import SnappyProofs.FrameCompress.X86_64Slices
import SnappyProofs.FrameCompress.X86_64BlockArgs

namespace Snappy.FrameCompress.X86_64

open X86
open Snappy.CompressBlock.X86_64

structure EncoderLayout (s : Invocation) (ready : Cpu) (position length preamble : Nat) : Prop where
  pc : ready.rip = blockBase s.place.code
  live : ready.ms = none
  image : Snappy.CompressBlock.X86_64.ImageLoaded (blockBase s.place.code) ready.mem
  count : (sourceLength ready).toNat = length
  chunkBound : length ≤ 65536
  source : sourceBase ready = s.place.source + BitVec.ofNat 64 position
  inputBound : position + length ≤ s.place.input.size
  table : ready.regs.rsi = s.place.scratch + 8#64
  scratchBound : 109272 ≤ s.place.scratchCapacity
  output : outputBase ready = s.place.scratch + BitVec.ofNat 64 (32776 + preamble)
  preambleBound : preamble ≤ 4
  descriptor : ready.regs.rdi = s.place.localBase
  cursor : ready.regs.rdx = s.place.localBase + 24#64
  stack : ready.regs.rsp = s.place.entryStack - 96#64
  link : callerTarget ready = s.place.code + 237#64

theorem EncoderLayout.input_slice {s : Invocation} {ready : Cpu} {position length preamble : Nat}
    (a : EncoderLayout s ready position length preamble) :
    inputExtent ready = slice s.place.payload position length := by
  simp [inputExtent, slice, a.count, a.source, Placement.payload]

theorem EncoderLayout.descriptor_slice {s : Invocation} {ready : Cpu} {position length preamble : Nat}
    (a : EncoderLayout s ready position length preamble) :
    descriptorExtent ready = slice s.place.stack 64 16 := by
  simp only [descriptorExtent, a.descriptor]
  congr 1
  exact (local_slice (s := s)).symm

theorem EncoderLayout.cursor_slice {s : Invocation} {ready : Cpu} {position length preamble : Nat}
    (a : EncoderLayout s ready position length preamble) :
    cursorExtent ready = slice s.place.stack 88 8 := by
  simp only [cursorExtent, a.cursor, Placement.localBase, slice, Placement.stack]
  congr 1
  bv_omega

theorem EncoderLayout.return_slice {s : Invocation} {ready : Cpu} {position length preamble : Nat}
    (a : EncoderLayout s ready position length preamble) :
    returnExtent ready = slice s.place.stack 56 8 := by
  simp only [returnExtent, a.stack, slice, Placement.stack]
  congr 1
  bv_omega

theorem EncoderLayout.stack_slice {s : Invocation} {ready : Cpu} {position length preamble : Nat}
    (a : EncoderLayout s ready position length preamble) :
    stackExtent ready = slice s.place.stack 0 56 := by
  simp only [stackExtent, a.stack, slice, Placement.stack]
  congr 1
  bv_omega

theorem EncoderLayout.table_slice {s : Invocation} {ready : Cpu} {position length preamble : Nat}
    (a : EncoderLayout s ready position length preamble) :
    tableExtent ready = slice s.place.workspace 8 32768 := by
  simp only [tableExtent, a.table, slice, Placement.workspace]

theorem EncoderLayout.output_slice {s : Invocation} {ready : Cpu} {position length preamble : Nat}
    (a : EncoderLayout s ready position length preamble) :
    outputExtent ready = slice s.place.workspace (32776 + preamble) (SnappyReference.blockBound length) := by
  simp only [outputExtent, a.output, a.count, slice, Placement.workspace]

theorem output_fits {s : Invocation} {ready : Cpu} {position length preamble : Nat}
    (a : EncoderLayout s ready position length preamble) :
    32776 + preamble + SnappyReference.blockBound length ≤ s.place.workspace.width := by
  have hn := a.chunkBound
  have hp := a.preambleBound
  have hs := a.scratchBound
  change 32776 + preamble + SnappyReference.blockBound length ≤ max s.place.scratchCapacity 8
  unfold SnappyReference.blockBound
  omega

theorem table_fits {s : Invocation} {ready : Cpu} {position length preamble : Nat}
    (a : EncoderLayout s ready position length preamble) :
    8 + 32768 ≤ s.place.workspace.width := by
  have hs := a.scratchBound
  change 8 + 32768 ≤ max s.place.scratchCapacity 8
  omega

theorem EncoderLayout.grants {s : Invocation} {ready : Cpu} {position length preamble : Nat}
    (entry : Entry s) (a : EncoderLayout s ready position length preamble) :
    InputGrants s.ram (blockBase s.place.code) ready := by
  have stackRead : ∀ x, s.place.stack.contains x → s.ram.readable x :=
    entry.readable s.place.stack (by simp)
  have stackWrite : ∀ x, s.place.stack.contains x → s.ram.writable x :=
    entry.writable s.place.stack (by simp)
  have scratchWrite : ∀ x, s.place.workspace.contains x → s.ram.writable x := by
    rw [workspace_width a.scratchBound]
    exact entry.writable _ (by simp)
  refine ⟨?_, ?_, ?_⟩
  · intro region member x hit
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl | rfl
    · rw [a.input_slice] at hit
      exact entry.readable s.place.payload (by simp) x (slice_contains a.inputBound hit)
    · rw [a.descriptor_slice] at hit
      exact stackRead x (slice_contains (by change _ ≤ 152; decide) hit)
    · rw [a.cursor_slice] at hit
      exact stackRead x (slice_contains (by change _ ≤ 152; decide) hit)
    · rw [a.return_slice] at hit
      exact stackRead x (slice_contains (by change _ ≤ 152; decide) hit)
    · rw [a.table_slice] at hit
      exact entry.readable s.place.workspace (by simp) x (slice_contains (table_fits a) hit)
    · rw [a.stack_slice] at hit
      exact stackRead x (slice_contains (by change _ ≤ 152; decide) hit)
  · intro region member x hit
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl
    · rw [a.output_slice] at hit
      exact scratchWrite x (slice_contains (output_fits a) hit)
    · rw [a.cursor_slice] at hit
      exact stackWrite x (slice_contains (by change _ ≤ 152; decide) hit)
    · rw [a.table_slice] at hit
      exact scratchWrite x (slice_contains (table_fits a) hit)
    · rw [a.stack_slice] at hit
      exact stackWrite x (slice_contains (by change _ ≤ 152; decide) hit)
  · exact entry.executable s.place.encoder (by simp [Placement.codeRegions])

theorem EncoderLayout.separation {s : Invocation} {ready : Cpu} {position length preamble : Nat}
    (entry : Entry s) (a : EncoderLayout s ready position length preamble) :
    CallSeparation (blockBase s.place.code) ready := by
  have stackSelf := entry.mapped s.place.stack (by simp)
  have scratchSelf := entry.mapped s.place.workspace (by simp)
  have stackScratch := entry.separatedStack s.place.workspace (by simp)
  have stackSource := entry.separatedStack s.place.payload (by simp [Placement.borrowed])
  have scratchSource := entry.separatedScratch s.place.payload (by simp [Placement.borrowed])
  have stackCode := entry.separatedStack s.place.encoder (by simp [Placement.borrowed, Placement.codeRegions])
  have scratchCode := entry.separatedScratch s.place.encoder (by simp [Placement.borrowed, Placement.codeRegions])
  have subOutput := output_fits a
  have subTable := table_fits a
  constructor
  · intro region member
    rw [a.output_slice]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [a.input_slice]
      exact slice_pair_outside subOutput a.inputBound scratchSource
    · rw [a.descriptor_slice]
      exact slice_pair_outside subOutput (by change _ ≤ 152; decide) stackScratch.symm
    · rw [a.cursor_slice]
      exact slice_pair_outside subOutput (by change _ ≤ 152; decide) stackScratch.symm
    · rw [a.table_slice]
      exact (slice_disjoint subOutput scratchSelf (by omega)).symm
    · rw [a.stack_slice]
      exact slice_pair_outside subOutput (by change _ ≤ 152; decide) stackScratch.symm
    · rw [a.return_slice]
      exact slice_pair_outside subOutput (by change _ ≤ 152; decide) stackScratch.symm
    · exact slice_outside subOutput scratchCode
  · intro region member
    rw [a.table_slice]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl | rfl
    · rw [a.input_slice]
      exact slice_pair_outside subTable a.inputBound scratchSource
    · rw [a.descriptor_slice]
      exact slice_pair_outside subTable (by change _ ≤ 152; decide) stackScratch.symm
    · rw [a.cursor_slice]
      exact slice_pair_outside subTable (by change _ ≤ 152; decide) stackScratch.symm
    · rw [a.stack_slice]
      exact slice_pair_outside subTable (by change _ ≤ 152; decide) stackScratch.symm
    · rw [a.return_slice]
      exact slice_pair_outside subTable (by change _ ≤ 152; decide) stackScratch.symm
    · exact slice_outside subTable scratchCode
  · intro region member
    rw [a.cursor_slice]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl
    · rw [a.input_slice]
      exact slice_pair_outside (by change _ ≤ 152; decide) a.inputBound stackSource
    · rw [a.descriptor_slice]
      exact (slice_disjoint (by change _ ≤ 152; decide) stackSelf (by decide)).symm
    · rw [a.stack_slice]
      exact (slice_disjoint (by change _ ≤ 152; decide) stackSelf (by decide)).symm
    · rw [a.return_slice]
      exact (slice_disjoint (by change _ ≤ 152; decide) stackSelf (by decide)).symm
    · exact slice_outside (by change _ ≤ 152; decide) stackCode
  · intro region member
    rw [a.stack_slice]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl
    · rw [a.input_slice]
      exact slice_pair_outside (by change _ ≤ 152; decide) a.inputBound stackSource
    · rw [a.descriptor_slice]
      exact slice_disjoint (by change _ ≤ 152; decide) stackSelf (by decide)
    · rw [a.return_slice]
      exact slice_disjoint (by change _ ≤ 152; decide) stackSelf (by decide)
    · exact slice_outside (by change _ ≤ 152; decide) stackCode

theorem EncoderLayout.userSpace {s : Invocation} {ready : Cpu} {position length preamble : Nat}
    (entry : Entry s) (a : EncoderLayout s ready position length preamble) :
    ∀ region ∈ [inputExtent ready, descriptorExtent ready, cursorExtent ready, outputExtent ready,
      tableExtent ready, stackExtent ready, returnExtent ready, codeExtent (blockBase s.place.code)],
      region.base.toNat + region.width ≤ 2 ^ 47 := by
  have stack := entry.mapped s.place.stack (by simp)
  have workspace := entry.mapped s.place.workspace (by simp)
  have source := entry.mapped s.place.payload (by simp [Placement.borrowed])
  intro region member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [a.input_slice]
    exact slice_user a.inputBound source
  · rw [a.descriptor_slice]
    exact slice_user (by change _ ≤ 152; decide) stack
  · rw [a.cursor_slice]
    exact slice_user (by change _ ≤ 152; decide) stack
  · rw [a.output_slice]
    exact slice_user (output_fits a) workspace
  · rw [a.table_slice]
    exact slice_user (table_fits a) workspace
  · rw [a.stack_slice]
    exact slice_user (by change _ ≤ 152; decide) stack
  · rw [a.return_slice]
    exact slice_user (by change _ ≤ 152; decide) stack
  · exact entry.mapped s.place.encoder (by simp [Placement.borrowed, Placement.codeRegions])

theorem EncoderLayout.callEntry {s : Invocation} {ready : Cpu} {position length preamble : Nat}
    (entry : Entry s) (a : EncoderLayout s ready position length preamble) :
    CallEntry s.ram (blockBase s.place.code) ready := by
  refine ⟨a.pc, a.live, a.image, a.grants entry, a.separation entry, a.userSpace entry,
    ?_, ?_, ?_, ?_, ?_, by rw [a.count]; exact a.chunkBound⟩
  · have user := a.userSpace entry (tableExtent ready) (by simp)
    change ready.regs.rsi.toNat + 32768 ≤ 2 ^ 47 at user
    omega
  · rw [a.stack, entry.stack_position]
    have := entry.stackRoom
    omega
  · rw [a.stack, entry.stack_position]
    have := entry.stackRoom
    have align := entry.stackAlign
    omega
  · rw [a.link]
    exact entry.code_target (region := s.place.wrapper) (by simp [Placement.codeRegions]) (i := 237) (by change 237 < 478; decide)
  · rw [a.link]
    rintro ⟨i, hi, equation⟩
    rw [blockBase] at equation
    change s.place.code + 237#64 = s.place.code - 1472#64 + BitVec.ofNat 64 i at equation
    change i < 864 at hi
    bv_omega

end Snappy.FrameCompress.X86_64

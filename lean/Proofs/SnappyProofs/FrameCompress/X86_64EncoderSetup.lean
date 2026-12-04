import SnappyProofs.FrameCompress.X86_64EncoderCall
import SnappyProofs.CompressBlock.X86_64StackMemory

namespace Snappy.FrameCompress.X86_64

open X86
open Snappy.CompressBlock.X86_64 (Extent ContainsByte sourceLength sourceBase outputBase callerTarget
  image_after_word_of_extent word_write_frame read_saved_word preserve_read_outside_writeN)

structure BeforeEncoder (s : Invocation) (state : Cpu) (position length preamble : Nat) : Prop where
  sp : state.regs.rsp = s.place.localBase
  scratch : state.regs.r13 = s.place.scratch
  cursor : state.regs.rdi = s.place.scratch + BitVec.ofNat 64 (32776 + preamble)
  startWord : state.mem.readSize .q s.place.localBase = s.place.source + BitVec.ofNat 64 position
  sizeWord : (state.mem.readSize .q (s.place.localBase + 8#64)).toNat = length
  sourceBytes : ∀ i b, s.place.input.toList[i]? = some b →
    state.mem.read (s.place.source + BitVec.ofNat 64 i) = b.toBitVec
  image : Snappy.CompressBlock.X86_64.ImageLoaded (blockBase s.place.code) state.mem
  chunkBound : length ≤ 65536
  inputBound : position + length ≤ s.place.input.size
  scratchBound : 109272 ≤ s.place.scratchCapacity
  preambleBound : preamble ≤ 4

private theorem local_addr (s : Invocation) (offset : Nat) :
    s.place.localBase + BitVec.ofNat 64 offset = (slice s.place.stack (64 + offset) 8).base := by
  have baseEq : s.place.localBase = (slice s.place.stack 64 8).base := (local_slice (s := s)).symm
  rw [baseEq]
  simp only [slice, BitVec.add_assoc, BitVec.ofNat_add_ofNat]

private theorem link_addr (s : Invocation) :
    s.place.localBase - 8#64 = (slice s.place.stack 56 8).base := by
  change s.place.entryStack - 88#64 - 8#64 = s.place.entryStack - 152#64 + 56#64
  bv_omega

private theorem untouchedWord {a b : Extent} (separation : a.separate b)
    (source : b.width = 8) (destination : a.width = 8)
    (memory : Mem) (written : Val) :
    (memory.writeSize .q a.base written).readSize .q b.base = memory.readSize .q b.base := by
  apply word_write_frame
  intro i hi affected
  have there : b.contains (b.base + BitVec.ofNat 64 i) := ⟨i, by rw [source]; exact hi, rfl⟩
  apply separation _ _ there
  obtain ⟨j, hj, hit⟩ := affected
  exact ⟨j, by rw [destination]; exact hj, hit⟩

theorem EncoderArgs.layout {s : Invocation} {state ready : Cpu} {position length preamble : Nat}
    (entry : Entry s) (before : BeforeEncoder s state position length preamble)
    (args : EncoderArgs s.place.code state ready) :
    EncoderLayout s ready position length preamble ∧
    (∀ i b, s.place.input.toList[i]? = some b →
      ready.mem.read (s.place.source + BitVec.ofNat 64 i) = b.toBitVec) := by
  let slot := slice s.place.stack 88 8
  let ra := slice s.place.stack 56 8
  let src := slice s.place.stack 64 8
  let len := slice s.place.stack 72 8
  have frame := entry.mapped s.place.stack (by simp)
  have slotBase : state.regs.rsp + 24#64 = slot.base := by rw [before.sp]; exact local_addr s 24
  have raBase : state.regs.rsp - 8#64 = ra.base := by rw [before.sp]; exact link_addr s
  have srcBase : state.regs.rsp = src.base := by rw [before.sp]; exact (local_slice (s := s)).symm
  have lenBase : state.regs.rsp + 8#64 = len.base := by rw [before.sp]; exact local_addr s 8
  have slotRa : ra.separate slot := slice_disjoint (by change 88 + 8 ≤ 152; decide) frame (by decide)
  have srcSlot : src.separate slot := slice_disjoint (by change 88 + 8 ≤ 152; decide) frame (by decide)
  have lenSlot : len.separate slot := slice_disjoint (by change 88 + 8 ≤ 152; decide) frame (by decide)
  have raSrc : ra.separate src := slice_disjoint (by change 64 + 8 ≤ 152; decide) frame (by decide)
  have raLen : ra.separate len := slice_disjoint (by change 72 + 8 ≤ 152; decide) frame (by decide)
  have pushMemory : ready.mem = (state.mem.writeSize .q slot.base state.regs.rdi).writeSize
      .q ra.base (s.place.code + 237#64) := by rw [args.mem, slotBase, raBase]
  have codeApart := entry.separatedStack s.place.encoder (by simp [Placement.borrowed, Placement.codeRegions])
  have inputApart := entry.separatedStack s.place.payload (by simp [Placement.borrowed])
  have slotInside {address : Val} (hit : slot.contains address) : s.place.stack.contains address :=
    slice_contains (by change 88 + 8 ≤ 152; decide) hit
  have raInside {address : Val} (hit : ra.contains address) : s.place.stack.contains address :=
    slice_contains (by change 56 + 8 ≤ 152; decide) hit
  have codeByte (i : Nat) (hi : i < 864) :
      s.place.encoder.contains (blockBase s.place.code + BitVec.ofNat 64 i) := ⟨i, hi, rfl⟩
  refine ⟨⟨args.pc, args.live, ?_, ?_, before.chunkBound, ?_, before.inputBound, ?_,
    before.scratchBound, ?_, before.preambleBound, args.span.trans before.sp,
    ?_, ?_, ?_⟩, ?_⟩
  · rw [pushMemory]
    apply image_after_word_of_extent (image_after_word_of_extent before.image _)
    · exact fun i hi hit => codeApart _ (raInside hit) (codeByte i hi)
    · exact fun i hi hit => codeApart _ (slotInside hit) (codeByte i hi)
  · unfold sourceLength
    rw [args.span, lenBase, pushMemory, untouchedWord raLen rfl rfl, untouchedWord lenSlot.symm rfl rfl]
    rw [← lenBase, before.sp, before.sizeWord]
  · unfold sourceBase
    rw [args.span, srcBase, pushMemory, untouchedWord raSrc rfl rfl, untouchedWord srcSlot.symm rfl rfl]
    rw [← srcBase, before.sp, before.startWord]
  · rw [args.scratch, before.scratch]
  · unfold outputBase
    rw [args.cursor, slotBase, pushMemory, untouchedWord slotRa rfl rfl, read_saved_word, before.cursor]
  · rw [args.cursor, before.sp]
  · rw [args.sp, before.sp, Placement.localBase]
    bv_omega
  · unfold callerTarget
    rw [args.sp, raBase, pushMemory, read_saved_word]
  · intro i byte member
    have count : s.place.input.toList.length = s.place.input.size := by
      rw [EthLib.Base.toList_eq_data_toList, Array.length_toList, ByteArray.size_data]
    have within : i < s.place.input.size := by
      have h := List.getElem?_eq_some_iff.mp member
      obtain ⟨inside, _⟩ := h
      omega
    have source : s.place.payload.contains (s.place.source + BitVec.ofNat 64 i) := ⟨i, within, rfl⟩
    rw [pushMemory]
    change ((state.mem.writeN slot.base state.regs.rdi 8).writeN ra.base (s.place.code + 237#64) 8).read _ = _
    rw [preserve_read_outside_writeN _ _ _ _ 8 (fun hit => inputApart _ (raInside hit) source),
      preserve_read_outside_writeN _ _ _ _ 8 (fun hit => inputApart _ (slotInside hit) source)]
    exact before.sourceBytes i byte member

end Snappy.FrameCompress.X86_64

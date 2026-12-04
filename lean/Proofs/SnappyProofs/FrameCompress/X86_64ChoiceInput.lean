import SnappyProofs.FrameCompress.X86_64CallFrames
import SnappyProofs.FrameCompress.X86_64EmitPhase

import SnappyProofs.FrameCompress.X86_64Loop
namespace Snappy.FrameCompress.X86_64
open X86
open Snappy.CompressBlock.X86_64 (spanBytes spanBytes_eq_of_reads spanBytes_append spanBytes_slice)

def encodedBody (length : Nat) (elements : ByteArray) : List UInt8 :=
  Snappy.FrameCompress.preamble length ++ elements.toList

private theorem dword_read_bits (m : Mem) (address : Val) {n width bit : Nat}
    (enough : n ≤ width) (inside : bit < 8 * n) :
    (m.readN address n).getLsbD bit = (m.readN address width).getLsbD bit := by
  induction n generalizing address width bit with
  | zero => omega
  | succ n ih =>
    cases width with
    | zero => omega
    | succ width =>
      simp only [Mem.readN, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft]
      by_cases low : bit < 8
      · simp [low]
      · have rest := ih (address := address + 1) (width := width) (bit := bit - 8)
          (by omega) (by omega)
        rw [rest]

private theorem checksum_read32 (m : Mem) (a : Val) :
    Value.trunc .d (m.readSize .d a) = Value.trunc .d (m.readSize .q a) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have mask : Size.d.mask = 0xffffffff#64 := by decide
  simp only [Value.trunc, BitVec.getLsbD_and, mask, BitVec.getLsbD_ofNat]
  by_cases inside : i < 32
  · have same := dword_read_bits m a (n := 4) (width := 8) (bit := i) (by decide) inside
    change (m.readSize .d a).getLsbD i = (m.readSize .q a).getLsbD i at same
    rw [same]
  · have clear : (0xffffffff : Nat).testBit i = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by decide : 0xffffffff < 2 ^ 32)
        (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)))
    simp [clear]

private theorem checksumWord_low (data : ByteArray) :
    Value.trunc .d (checksumWord data) = checksumWord data := by
  apply BitVec.eq_of_toNat_eq
  rw [lowDword, checksumWord, BitVec.toNat_setWidth]
  have fits := (EthLib.Networking.Snappy.maskedCrc data).toBitVec.isLt
  rw [Nat.mod_eq_of_lt (by omega)]

structure SelectionRegisters (s : Invocation) (finish : Cpu) (position offset : Nat) : Prop where
  source : finish.regs.rbx = s.place.source
  readyAt : finish.regs.r15 = BitVec.ofNat 64 position
  output : finish.regs.rbp = s.place.target + BitVec.ofNat 64 offset
  scratch : finish.regs.r13 = s.place.scratch

set_option maxRecDepth 140000 in
theorem replay_choice_input {s : Invocation} {before crc prewritten ready finish : Cpu}
    {position count cursor : Nat} {data : ByteArray} {head} {middle events : List Observation}
    (entry : Entry s)
    (digest : ChecksumPhase s before crc position count head middle)
    (preamble : PreambleResult s crc prewritten position count)
    (encode : EncodePhase s prewritten ready finish position count data events)
    (registered : SelectionRegisters s finish position cursor)
    (targetFits : cursor + 8 + count ≤ s.place.outputCapacity) :
    EmitReady s finish (chunkBytes s position count) (encodedBody count data) position cursor := by
  let source := chunkBytes s position count
  let block := encodedBody count data
  have inputSize : source.toList.length = count := by
    rw [input_list_size, chunk_size encode.layout.inputBound]
  have maxWidth := encode.layout.chunkBound
  have encodedSize : data.size ≤ SnappyReference.blockBound count := by
    have h := encode.compressed.encoding.1
    rwa [chunk_size encode.layout.inputBound] at h
  have preLen := Snappy.FrameCompress.preamble_size count maxWidth
  have totalLength : block.length = (Snappy.FrameCompress.preamble count).length + data.size := by
    simp [block, encodedBody, input_list_size]
  have wordLength : block.length < 2 ^ 64 := by
    rw [totalLength]
    unfold SnappyReference.blockBound at encodedSize
    omega
  have scratch : payloadBase finish = preambleAt s.place := by
    rw [payloadBase, preambleAt, registered.scratch]
    rfl
  have rawStart : finish.regs.rbx + finish.regs.r15 = s.place.source + BitVec.ofNat 64 position := by
    rw [registered.source, registered.readyAt]
  have wrapper := encode.args.frame preamble.ready.sp
  have callee := encode.compressed.frame encode.layout
  have validImage : ImageLoaded s.place.code finish.mem := by
    have middle := wrapper.wrapper preamble.image (fun a code => by
      rintro (h | h)
      · exact entry.separatedStack s.place.wrapper (by simp [Placement.borrowed, Placement.codeRegions]) _
          (slice_contains (by change _ ≤ 152; decide) h) code
      · exact entry.separatedStack s.place.wrapper (by simp [Placement.borrowed, Placement.codeRegions]) _
          (slice_contains (by change _ ≤ 152; decide) h) code)
    apply callee.wrapper middle
    intro a code
    rintro (h | h | h)
    · exact entry.separatedScratch s.place.wrapper (by simp [Placement.borrowed, Placement.codeRegions]) _ h code
    · exact entry.separatedStack s.place.wrapper (by simp [Placement.borrowed, Placement.codeRegions]) _
        (slice_contains (by change _ ≤ 152; decide) h) code
    · exact entry.separatedStack s.place.wrapper (by simp [Placement.borrowed, Placement.codeRegions]) _
        (slice_contains (by change _ ≤ 152; decide) h) code
  have readQ (off : Nat) (chosen : off = 8 ∨ off = 16) :
      finish.mem.readSize .q (s.place.localBase + BitVec.ofNat 64 off) =
        prewritten.mem.readSize .q (s.place.localBase + BitVec.ofNat 64 off) := by
    apply Mem.readN_congr
    exact encode.keeps_slot entry preamble.ready.sp off chosen
  have readCount : (chunkCount finish).toNat = source.toList.length := by
    unfold chunkCount
    rw [encode.compressed.stack]
    have h := readQ 8 (.inl rfl)
    change finish.mem.readSize .q (s.place.localBase + 8#64) = _ at h
    rw [h, preamble.ready.sizeWord, inputSize]
  have blockMask : Value.trunc .d (finish.mem.readSize .d (finish.regs.rsp + 16#64)) = checksumWord source := by
    rw [encode.compressed.stack, checksum_read32]
    have word := readQ 16 (.inr rfl)
    change finish.mem.readSize .q (s.place.localBase + 16#64) = _ at word
    rw [word]
    have wraps : prewritten.mem.readSize .q (s.place.localBase + 16#64) =
        crc.mem.readSize .q (s.place.localBase + 16#64) := by
      apply Mem.readN_congr
      intro i hi
      change i < 8 at hi
      have address : (s.place.stack).contains (s.place.localBase + 16#64 + BitVec.ofNat 64 i) := by
        exact checksum_slot_inside (word := s.place.localBase + 16#64)
          (by simp [checksumSlots]) ⟨i, hi, rfl⟩
      apply preamble.written.outside
      intro written
      have h : (slice s.place.workspace 32776 (Snappy.FrameCompress.preamble count).length).contains _ := written
      have cap := preamble.ready.scratchBound
      have fit : 32776 + (Snappy.FrameCompress.preamble count).length ≤ s.place.workspace.width := by
        change 32776 + (Snappy.FrameCompress.preamble count).length ≤ max s.place.scratchCapacity 8
        omega
      have area := slice_contains fit h
      exact entry.separatedStack s.place.workspace (by simp) _ address area
    rw [wraps, digest.mask, checksumWord_low]
  have pureEncoded : spanBytes finish.mem (preambleAt s.place) block.length = block := by
    rw [totalLength, spanBytes_append, encode.keptPreamble, preamble.written.contents]
    have eq : preambleAt s.place + BitVec.ofNat 64 (Snappy.FrameCompress.preamble count).length =
        s.place.scratch + BitVec.ofNat 64 (32776 + (Snappy.FrameCompress.preamble count).length) := by
      simp only [preambleAt, blockOffset, BitVec.add_assoc, BitVec.ofNat_add_ofNat]
    rw [eq, encode.compressed.output]
    rfl
  have byteCount : (encodedCount finish).toNat = block.length := by
    unfold encodedCount
    rw [encode.compressed.stack, encode.compressed.cursor, scratch, preambleAt, blockOffset, totalLength]
    have cancel (base : Val) (n k : Nat) :
        base + BitVec.ofNat 64 (32776 + n) + BitVec.ofNat 64 k - (base + BitVec.ofNat 64 32776) =
          BitVec.ofNat 64 (n + k) := by
      rw [BitVec.ofNat_add, BitVec.ofNat_add]
      bv_omega
    rw [cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by rwa [totalLength] at wordLength)]
  have blocks : spanBytes finish.mem (finish.regs.rbx + finish.regs.r15) source.toList.length = source.toList := by
    rw [rawStart, inputSize, spanBytes_slice encode.layout.inputBound]
    have full : spanBytes finish.mem s.place.source s.place.input.size = s.place.input.toList := by
      apply span_of_input
      intro i b h
      have valid : i < s.place.input.size := by
        obtain ⟨inside, _⟩ := List.getElem?_eq_some_iff.mp h
        have size := input_list_size s.place.input
        omega
      let a := s.place.source + BitVec.ofNat 64 i
      have input : s.place.payload.contains a := ⟨i, valid, rfl⟩
      have noStack : ¬s.place.stack.contains a :=
        fun hit => entry.separatedStack s.place.payload (by simp [Placement.borrowed]) a hit input
      have noWork : ¬s.place.workspace.contains a :=
        fun hit => entry.separatedScratch s.place.payload (by simp [Placement.borrowed]) a hit input
      have rest := callee a (by
        rintro (touch | touch | touch)
        · exact noWork touch
        · exact noStack (slice_contains (by change _ ≤ 152; decide) touch)
        · exact noStack (slice_contains (by change _ ≤ 152; decide) touch))
      have initial := wrapper a (by
        rintro (touch | touch)
        · exact noStack (slice_contains (by change _ ≤ 152; decide) touch)
        · exact noStack (slice_contains (by change _ ≤ 152; decide) touch))
      exact rest.trans (initial.trans (preamble.ready.sourceBytes i b h))
    rw [full]
    have same : source.toList = (s.place.input.toList.drop position).take count := by
      rw [EthLib.Base.toList_eq_data_toList source]
      exact List.toList_data_toByteArray
    exact same.symm
  have selectTarget : canonical (s.place.code + 344#64) = true :=
    entry.code_target (region := s.place.wrapper) (by simp [Placement.codeRegions]) (i := 344) (by change _ < 478; decide)
  exact ⟨⟨encode.compressed.pc, encode.compressed.live, validImage, selectTarget,
    readCount, byteCount, by rw [inputSize]; exact maxWidth, blockMask, blocks, scratch.symm ▸ pureEncoded⟩,
    rawStart, scratch, preamble.ready.scratchBound, by rw [inputSize]; exact preamble.ready.inputBound,
    registered.output, by rw [inputSize]; exact targetFits⟩

end Snappy.FrameCompress.X86_64

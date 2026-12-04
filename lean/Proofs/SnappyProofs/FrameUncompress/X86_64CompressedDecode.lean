import SnappyProofs.FrameUncompress.X86_64CompressedBlockTrace
import SnappyProofs.FrameUncompress.X86_64CompressedReader
import SnappyProofs.FrameUncompress.X86_64BlockSetup
import SnappyProofs.FrameUncompress.X86_64ChecksumSetup

namespace Snappy.FrameUncompress.X86_64

open X86 SnappyReference
open Snappy.ReadLength.X86_64 (Access Region distinctAddresses)
open Snappy.GetUncompressedLength.X86_64 (readOtherWord readSize_writeSize_q validSubregion)
open Snappy.UncompressBlock.X86_64 (sourceBytes outputSize outputBase OutputByte
  CellsUnchangedOutsideOutput Corresponds readSize_eq_of_outside)

structure CompressedDecode (start : Invocation) (before after : Cpu) (dst : Region)
    (result : Except Refusal ByteArray) : Prop where
  live : after.ms = none
  memory : CellFrame start after.mem
  stack : after.regs.rsp = start.place.frameStart + 8#64
  kept : CompressedRegisters after = CompressedRegisters before
  outside : ∀ a, ¬(⟨start.place.frameStart, 40⟩ : Region).contains a 1 → ¬dst.contains a 1 →
    after.mem.read a = before.mem.read a
  result : match result with
    | .error _ => after.rip = start.place.code + 498#64
    | .ok bytes => Checksum.Setup start after dst.base bytes

theorem compressedDecodeLength {payload : List UInt8} {size : Nat} {bytes : ByteArray}
    (ok : uncompressBlock payload size = .ok bytes) : bytes.size = size := by
  unfold uncompressBlock at ok
  cases model : EthLib.Networking.Snappy.decompressElements size payload ByteArray.empty payload.length with
  | error e => simp [model, bind, Except.bind, Except.mapError] at ok
  | ok output =>
    by_cases length : output.size = size
    · have : output = bytes := by simpa [model, bind, Except.bind, Except.mapError, length, pure, Except.pure] using ok
      simpa [← this] using length
    · simp [model, bind, Except.bind, Except.mapError, length] at ok

theorem compressedDecodeRefusal {payload : List UInt8} {size : Nat} {why : Refusal}
    (failed : uncompressBlock payload size = .error why) : why = .corrupt := by
  unfold uncompressBlock at failed
  cases model : EthLib.Networking.Snappy.decompressElements size payload ByteArray.empty payload.length with
  | error e => simpa [model, bind, Except.bind, Except.mapError] using failed.symm
  | ok output =>
    by_cases length : output.size = size
    · simp [model, bind, Except.bind, Except.mapError, length] at failed
    · simpa [model, bind, Except.bind, Except.mapError, length] using failed.symm

private theorem decoderOutside {start : Invocation} (entry : Entry start)
    {initial : Cpu} {src dst : Region} (ready : Decoder.Ready start initial src dst)
    {address : Val} (outside : ¬dst.contains address 1) : ¬OutputByte initial address := by
  rintro ⟨i, within, equal⟩
  rw [ready.outputCount] at within
  rw [equal, ready.outputAddress] at outside
  exact outside (laneInRegion (validSubregion (entry.mutableValid (by simp [Placement.mutable])) ready.outputWithin)
    (show dst.contains dst.base dst.size from ⟨Nat.le_refl _, Nat.le_refl _⟩) within)

def CompressedDecoderSchedule (start : Invocation) (src dst : Region)
    (elements : List UInt8) (trace : List (List Access)) : Prop :=
  ∃ call ret count core, Decoder.Ready start call src dst ∧ sourceBytes call = elements ∧
    Snappy.UncompressBlock.X86_64.expected.runs (Decoder.decoderState start call) ret count core ∧
    trace = Decoder.setupEvents start.place ++
      (core.map (List.map blockAccess) ++ Decoder.returnEvents start.place)

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 25000 in
theorem replayCompressedDecodeDetailed {start : Invocation} (entry : Entry start) {s : Cpu}
    {src dst : Region} {elements : List UInt8}
    (setup : Decoder.Setup start s src dst)
    (len : src.size = elements.length)
    (input : ∀ i (fits : i < elements.length), s.mem.read (src.base + BitVec.ofNat 64 i) = (elements[i]'fits).toBitVec) :
    ∃ final trace, Path start.place.code trace s final ∧ trace.length ≤ 556 * elements.length + 21 ∧
      CompressedDecode start s final dst (uncompressBlock elements dst.size) ∧
      CompressedDecoderSchedule start src dst elements trace ∧
      (∀ past, (∀ a, (localSlot start.place 8 16).contains a 1 → Written past a) →
        OwnsRows start.place past trace) := by
  obtain ⟨call, p0, ready, callMem, _, kept0⟩ := Decoder.replaySetupDetailed entry setup
  obtain ⟨ret, count, events, ran, p1, ref, leafFootprint, abi, atReturn, liveMem, bound⟩ := Decoder.runBlock entry ready
  have typed := Decoder.typedEntry entry ready
  have effects := (Snappy.UncompressBlock.X86_64.completed_correct typed ran.1).memory
  have retLive := abi.2.2.1
  obtain ⟨final, p2, working, regs, finalMem, pc, kept2⟩ :=
    Decoder.replayReturnDetailed entry atReturn retLive liveMem
  have kept := kept2.trans (abi.2.2.2.trans kept0)
  have stack : final.regs.rsp = start.place.frameStart + 8#64 := by
    rw [regs, abi.1]
    change call.regs.rsp + 8#64 = _
    rw [ready.stack]
  have pureSetup (a : Val) (outside : ¬(⟨start.place.frameStart, 40⟩ : Region).contains a 1) :
      call.mem.read a = s.mem.read a := by
    rw [callMem]
    have last := compressedWriteOutside entry
      ((s.mem.writeSize .q (start.place.frameStart + 24#64) dst.base).writeSize .q
        (start.place.frameStart + 32#64) s.regs.rax)
      outside (offset := 0) (by decide) (start.place.code + 404#64)
    have lastAt : _ = _ := last
    change (((s.mem.writeSize .q (start.place.frameStart + 24#64) dst.base).writeSize .q
      (start.place.frameStart + 32#64) s.regs.rax).writeSize .q (start.place.frameStart + 0#64)
      (start.place.code + 404#64)).read a = _ at lastAt
    rw [BitVec.add_zero] at lastAt
    rw [lastAt, compressedWriteOutside entry _ outside (offset := 32) (by decide),
      compressedWriteOutside entry _ outside (offset := 24) (by decide)]
  have elementsAt : sourceBytes call = elements := by
    unfold sourceBytes
    rw [ready.sourceCount, ready.sourceAddress, len]
    apply List.ext_getElem
    · simp
    · intro i _ inside
      simp only [List.getElem_map, List.getElem_range]
      have srcArea : start.place.framedBytes ∈ start.place.borrowed := by simp [Placement.borrowed]
      have insideInput := laneInRegion (entry.borrowedValid srcArea) ready.inputWithin (len.symm ▸ inside)
      have withoutScratch : ¬(⟨start.place.frameStart, 40⟩ : Region).contains
          (src.base + BitVec.ofNat 64 i) 1 := by
        intro hits
        have scratch : start.place.scratch ∈ start.place.mutable := by simp [Placement.mutable]
        have inScratch : start.place.scratch.contains (src.base + BitVec.ofNat 64 i) 1 :=
          ⟨hits.1, by
            have high := hits.2
            change _ ≤ start.place.frameStart.toNat + 112
            change _ ≤ start.place.frameStart.toNat + 40 at high
            omega⟩
        exact distinctAddresses (entry.disjointWrites _ scratch _ (by simp [Placement.borrowed])) inScratch insideInput
      rw [pureSetup _ withoutScratch, input i inside]
  have evaluated : Corresponds call ret.cpu (uncompressBlock elements dst.size) := by
    change Corresponds call ret.cpu (Snappy.UncompressBlock.X86_64.reference call) at ref
    simpa only [Snappy.UncompressBlock.X86_64.reference, elementsAt, ready.outputCount] using ref
  refine ⟨final, _, p0.append (p1.append p2), ?_, ⟨working, finalMem.symm ▸ liveMem, stack, kept, ?_, ?_⟩,
    ⟨call, ret, count, events, ready, elementsAt, ran, rfl⟩, ?_⟩
  · have eventLength := ran.2.1
    simp [Decoder.setupEvents, Decoder.returnEvents, len] at bound ⊢
    omega
  · intro a outsideLocal outsideDest
    rw [finalMem]
    exact (effects.read_eq a (decoderOutside entry ready outsideDest)).trans (pureSetup a outsideLocal)
  · cases result : uncompressBlock elements dst.size with
    | error why =>
      rw [result] at evaluated
      change ret.cpu.regs.rax = 2 at evaluated
      simpa [evaluated] using pc
    | ok bytes =>
      rw [result] at evaluated
      obtain ⟨status, payload⟩ := evaluated
      have sizeMatches := compressedDecodeLength result
      have localKeeps (offset : Nat) (fits : offset + 8 ≤ 112) :
          ret.cpu.mem.readSize .q (start.place.frameStart + BitVec.ofNat 64 offset) =
            call.mem.readSize .q (start.place.frameStart + BitVec.ofNat 64 offset) := by
        apply readSize_eq_of_outside effects
        intro i lane
        apply decoderOutside entry ready
        intro inside
        have scratch : start.place.scratch ∈ start.place.mutable := by simp [Placement.mutable]
        have output : start.place.outputBytes ∈ start.place.mutable := by simp [Placement.mutable]
        have slot := localOwned entry (offset := offset) (width := 8) fits (by decide)
        have atStack := laneInRegion (entry.mutableValid scratch) slot lane
        have atOutput := Snappy.GetUncompressedLength.X86_64.containsTrans ready.outputWithin inside
        exact distinctAddresses ((List.pairwise_cons.mp entry.disjointOwned).1 _ (by simp)) atStack atOutput
      have desc : call.mem.readSize .q (start.place.frameStart + 24#64) = dst.base := by
        simpa only [outputBase, Snappy.UncompressBlock.X86_64.outputHeader, ready.outputDescriptor] using ready.outputAddress
      have size : (call.mem.readSize .q (start.place.frameStart + 32#64)).toNat = dst.size := by
        have h := ready.outputCount
        unfold outputSize Snappy.UncompressBlock.X86_64.outputHeader at h
        rw [ready.outputDescriptor, BitVec.add_assoc] at h
        exact h
      refine ⟨by simpa [status] using pc, working, finalMem.symm ▸ liveMem, stack, ?_, ?_, ?_, ?_⟩
      · rw [finalMem, localKeeps 24 (by decide), desc]
      · rw [finalMem, localKeeps 32 (by decide), size, sizeMatches]
      · rw [sizeMatches]; exact ready.outputWithin
      · rw [finalMem, ← ready.outputAddress]
        exact payload

  · intro past sourceWritten
    exact (decoderSetupOwned entry past).append
      ((CompressedBlockTrace.decoderLeafOwned entry ready leafFootprint
        (fun _ old => CompressedBlockTrace.decoderArgumentsWritten entry ready sourceWritten old)).append
          (decoderReturnOwned entry _))

theorem replayCompressedDecode {start : Invocation} (entry : Entry start) {s : Cpu}
    {src dst : Region} {elements : List UInt8}
    (setup : Decoder.Setup start s src dst)
    (len : src.size = elements.length)
    (input : ∀ i (fits : i < elements.length), s.mem.read (src.base + BitVec.ofNat 64 i) = (elements[i]'fits).toBitVec) :
    ∃ final trace, Path start.place.code trace s final ∧ trace.length ≤ 556 * elements.length + 21 ∧
      CompressedDecode start s final dst (uncompressBlock elements dst.size) := by
  obtain ⟨final, trace, path, cost, post, _, _⟩ := replayCompressedDecodeDetailed entry setup len input
  exact ⟨final, trace, path, cost, post⟩

end Snappy.FrameUncompress.X86_64

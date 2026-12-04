import SnappyProofs.Uncompress.X86_64DecoderEntry
import SnappyProofs.Uncompress.ARM64Reference

namespace Snappy.Uncompress.X86_64

open X86
open Snappy.ReadLength.X86_64 (CallState containsOffset distinctAddresses)
open Snappy.UncompressBlock.X86_64 (sourceBytes sourceSize sourceBase OutputByte)

theorem decoder_original_byte {s : Invocation} {reader : CallState} {before : Cpu} {n used : Nat}
    (entry : Entry s) (ready : GuardReady s reader before n used)
    (layout : DecoderLayout s before n used)
    (reference : Snappy.ReadLength.X86_64.callReference (readerStart s) reader)
    {address : Val} (outside : ¬s.place.stack.contains address 1) :
    (decoderPreparation before).mem.read address = s.cpu.mem.read address := by
  rw [layout.written, ready.memory]
  rw [stack_store_outside entry (decoder_slot_bounds s n used) outside, readerMemory entry reference]
  exact stack_store_outside entry (returnedWriteBounds s) outside

set_option maxHeartbeats 1600000 in
theorem decoder_source_bytes {s : Invocation} {reader : CallState} {before : Cpu} {n used : Nat}
    (entry : Entry s) (ready : GuardReady s reader before n used)
    (layout : DecoderLayout s before n used)
    (reference : Snappy.ReadLength.X86_64.callReference (readerStart s) reader) :
    sourceBytes (decoderPreparation before) = s.place.bytes.drop used := by
  apply List.ext_getElem
  · simp [sourceBytes, layout.inputSize]
  · intro index left right
    have fits : used + index < s.place.bytes.length := by rw [List.length_drop] at right; omega
    let value := s.place.bytes[used + index]'fits
    have item : s.place.bytes[used + index]? = some value := by simp [value, fits]
    have inside := containsOffset entry.inputValid (offset := used + index) (width := 1)
      (by rw [← entry.inputSize]; omega) (by decide)
    have outside : ¬s.place.stack.contains (s.place.input.base + BitVec.ofNat 64 (used + index)) 1 :=
      fun overlapping => distinctAddresses (entry.stackSeparate _ (by simp)) overlapping inside
    simp only [sourceBytes, List.getElem_map, List.getElem_range, List.getElem_drop]
    rw [layout.inputBase, BitVec.add_assoc, ← BitVec.ofNat_add,
      decoder_original_byte entry ready layout reference outside, entry.bytes _ _ item]

theorem reference_for_decoder {s : Invocation} {reader : CallState} {before : Cpu} {n used : Nat}
    (entry : Entry s) (ready : GuardReady s reader before n used)
    (layout : DecoderLayout s before n used)
    (reference : Snappy.ReadLength.X86_64.callReference (readerStart s) reader) :
    Snappy.UncompressBlock.X86_64.reference (decoderPreparation before) =
      SnappyReference.uncompressBlock (s.place.bytes.drop used) n := by
  unfold Snappy.UncompressBlock.X86_64.reference
  rw [decoder_source_bytes entry ready layout reference, layout.outputSize]

theorem decode_unchanged {s : Invocation} {reader : CallState} {before : Cpu} {n used count : Nat}
    {final : Snappy.UncompressBlock.X86_64.CallState} {trace}
    (entry : Entry s) (ready : GuardReady s reader before n used)
    (layout : DecoderLayout s before n used)
    (reference : Snappy.ReadLength.X86_64.callReference (readerStart s) reader)
    (run : DecodeTransition (decoderState s (decoderPreparation before)) final count trace)
    {address : Val} (outsideStack : ¬s.place.stack.contains address 1)
    (outsideOutput : ¬s.place.outputRegion.contains address 1) :
    final.cpu.mem.read address = s.cpu.mem.read address := by
  have writable := output_slice_inside entry ready.capacity
  have excludes : ¬ OutputByte (decoderPreparation before) address := by
    intro h
    obtain ⟨lane, within, same⟩ := h
    rw [layout.outputSize] at within
    rw [layout.outputBase] at same
    have valid := Snappy.GetUncompressedLength.X86_64.validSubregion entry.outputValid writable
    have belongs := containsOffset valid (offset := lane) (width := 1) (by change lane + 1 ≤ n; omega) (by decide)
    exact outsideOutput (Snappy.GetUncompressedLength.X86_64.containsTrans writable (same.symm ▸ belongs))
  exact (run.effects.1.read_eq address excludes).trans (decoder_original_byte entry ready layout reference outsideStack)

end Snappy.Uncompress.X86_64

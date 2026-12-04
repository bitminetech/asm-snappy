import SnappyProofs.Uncompress.X86_64DecoderResult

namespace Snappy.Uncompress.X86_64

open X86
open Snappy.ReadLength.X86_64 (CallState Site containsOffset distinctAddresses offsetNat)
open Snappy.GetUncompressedLength.X86_64 (containsTrans readWordOfBytes validSubregion readSize_writeSize_q)
open Snappy.UncompressBlock.X86_64 (OutputByte)

theorem decoder_output_contains {s : Invocation} {reader : CallState} {before : Cpu} {n used : Nat}
    (entry : Entry s) (ready : GuardReady s reader before n used) (layout : DecoderLayout s before n used)
    {address : Val} (output : OutputByte (decoderPreparation before) address) :
    (s.place.outputSlice n).contains address 1 := by
  obtain ⟨lane, fits, same⟩ := output
  rw [layout.outputSize] at fits
  rw [layout.outputBase] at same
  have contained := output_slice_inside entry ready.capacity
  have valid := validSubregion entry.outputValid contained
  have byte := containsOffset valid (offset := lane) (width := 1) (by change lane + 1 ≤ n; omega) (by decide)
  exact same.symm ▸ byte

theorem decoded_stack_word {s : Invocation} {reader : CallState} {before : Cpu} {n used count offset : Nat}
    {final : Snappy.UncompressBlock.X86_64.CallState} {trace}
    (entry : Entry s) (ready : GuardReady s reader before n used) (layout : DecoderLayout s before n used)
    (run : DecodeTransition (decoderState s (decoderPreparation before)) final count trace)
    (within : offset + 8 ≤ 56) :
    final.cpu.mem.readSize .q (s.place.slot offset) = (decoderPreparation before).mem.readSize .q (s.place.slot offset) := by
  apply readWordOfBytes
  intro lane fits
  apply run.effects.1.read_eq
  intro output
  have out := containsTrans (output_slice_inside entry ready.capacity) (decoder_output_contains entry ready layout output)
  have inside := stack_access entry (offset := offset + lane) (width := 1) (by omega) (by decide)
  rw [← slot_add] at inside
  exact distinctAddresses (entry.stackSeparate _ (by simp)) inside out

theorem decoder_saves_frame_words {s : Invocation} {r : CallState} {before : Cpu} {n used : Nat}
    (entry : Entry s) (ready : GuardReady s r before n used) (layout : DecoderLayout s before n used)
    (reference : Snappy.ReadLength.X86_64.callReference (readerStart s) r) :
    (decoderPreparation before).mem.readSize .q (s.place.slot 40) = s.cpu.regs.rbx ∧
    (decoderPreparation before).mem.readSize .q (s.place.slot 48) = returnAddress s := by
  rw [layout.written, ready.memory]
  have stops : ∀ row ∈ decoderSlots s n used, row.1 + 8 ≤ 40 := by
    intro row listed
    simp only [decoderSlots, List.mem_cons, List.not_mem_nil, or_false] at listed
    rcases listed with rfl | rfl | rfl | rfl | rfl <;> simp
  have atSaved := readStackAcross entry r.cpu.mem (offset := 40) (by decide) _
    (decoder_slot_bounds s n used) (fun row listed => .inr (stops row listed))
  have atReturn := readStackAcross entry r.cpu.mem (offset := 48) (by decide) _
    (decoder_slot_bounds s n used) (fun row listed => .inr (Nat.le_trans (stops row listed) (by decide)))
  exact ⟨atSaved.trans (savedWord entry reference), atReturn.trans (returnWord entry reference)⟩

theorem decoder_keeps_wrapper_image {s : Invocation} {reader : CallState} {before : Cpu} {n used count : Nat}
    {final : Snappy.UncompressBlock.X86_64.CallState} {trace}
    (entry : Entry s) (ready : GuardReady s reader before n used) (layout : DecoderLayout s before n used)
    (reference : Snappy.ReadLength.X86_64.callReference (readerStart s) reader)
    (run : DecodeTransition (decoderState s (decoderPreparation before)) final count trace) :
    ImageLoaded s.place.code final.cpu.mem := by
  intro site member
  apply Eq.trans _ (entry.wrapperImage site member)
  unfold Site.bytesAt
  apply List.map_congr_left
  intro lane within
  congr 1
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have bound := (siteFits site member).1
  have fits := List.mem_range.mp within
  have here := containsOffset entry.layout.wrapperValid (offset := site.offset + lane) (width := 1)
    (by change site.offset + lane + 1 ≤ 143; omega) (by decide)
  exact decode_unchanged entry ready layout reference run
    (fun overlap => distinctAddresses (entry.stackSeparate s.place.wrapperCode (by simp)) overlap here)
    (fun overlap => distinctAddresses (entry.outputSeparate s.place.wrapperCode (by simp)) overlap here)

theorem decoder_keeps_capacity {s : Invocation} {reader : CallState} {before : Cpu} {n used count : Nat}
    {final : Snappy.UncompressBlock.X86_64.CallState} {trace}
    (entry : Entry s) (ready : GuardReady s reader before n used) (layout : DecoderLayout s before n used)
    (reference : Snappy.ReadLength.X86_64.callReference (readerStart s) reader)
    (run : DecodeTransition (decoderState s (decoderPreparation before)) final count trace) :
    final.cpu.mem.readSize .q s.place.output = s.cpu.mem.readSize .q s.place.output := by
  apply readWordOfBytes
  intro lane fits
  let address := s.place.output + BitVec.ofNat 64 lane
  have initial := containsOffset entry.outputValid (offset := lane) (width := 1)
    (by change lane + 1 ≤ max 8 s.place.capacity; omega) (by decide)
  have outside : ¬s.place.stack.contains address 1 :=
    fun overlap => distinctAddresses (entry.stackSeparate _ (by simp)) overlap initial
  have noPayload : ¬ OutputByte (decoderPreparation before) address := by
    intro payload
    have inSpan := (decoder_output_contains entry ready layout payload).1
    have a := offsetNat entry.outputValid (offset := lane)
      (by change lane < max 8 s.place.capacity; omega)
    have dst := offsetNat entry.outputValid (offset := 24)
      (by change 24 < max 8 s.place.capacity
          have resultPositive : 0 < n := by
            obtain ⟨i, inside, _⟩ := payload
            rw [layout.outputSize] at inside
            omega
          have space := ready.capacity
          omega)
    change (s.place.output + 24#64).toNat ≤ (s.place.output + BitVec.ofNat 64 lane).toNat at inSpan
    rw [show (s.place.output + 24#64).toNat = s.place.output.toNat + 24 from dst,
      show (s.place.output + BitVec.ofNat 64 lane).toNat = s.place.output.toNat + lane from a] at inSpan
    omega
  exact (run.effects.1.read_eq address noPayload).trans (decoder_original_byte entry ready layout reference outside)

end Snappy.Uncompress.X86_64

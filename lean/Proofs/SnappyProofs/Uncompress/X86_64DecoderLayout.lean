import SnappyProofs.Uncompress.X86_64Ready
import SnappyProofs.Uncompress.X86_64PrepareDecoder
import SnappyProofs.Uncompress.X86_64Callees

namespace Snappy.Uncompress.X86_64

open X86
open Snappy.ReadLength.X86_64 (CallState)
open Snappy.GetUncompressedLength.X86_64 (readOtherWord readSize_writeSize_q)
open Snappy.UncompressBlock.X86_64 (sourceHeader outputHeader sourceBase sourceSize outputBase outputSize callerLink)

def decoderSlots (start : Invocation) (n used : Nat) : List (Nat × Val) :=
  [(8, start.place.input.base + BitVec.ofNat 64 used), (16, inputCount start - BitVec.ofNat 64 used),
    (24, start.place.output + 24#64), (32, BitVec.ofNat 64 n), (0, start.place.code + 106#64)]

theorem decoder_slot_bounds (start : Invocation) (n used : Nat) :
    ∀ row ∈ decoderSlots start n used, row.1 + 8 ≤ 56 := by
  intro row member
  simp only [decoderSlots, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl <;> simp

structure DecoderLayout (start : Invocation) (before : Cpu) (n used : Nat) : Prop where
  running : (decoderPreparation before).ms = none
  pc : (decoderPreparation before).rip = decoderBase start.place.code
  stack : (decoderPreparation before).regs.rsp = start.place.frame
  inputDescriptor : sourceHeader (decoderPreparation before) = start.place.slot 8
  outputDescriptor : outputHeader (decoderPreparation before) = start.place.slot 24
  destination : (decoderPreparation before).regs.rbx = start.place.output
  inputBase : sourceBase (decoderPreparation before) = start.place.input.base + BitVec.ofNat 64 used
  inputSize : sourceSize (decoderPreparation before) = start.place.bytes.length - used
  outputBase : outputBase (decoderPreparation before) = start.place.output + 24#64
  outputSize : outputSize (decoderPreparation before) = n
  link : callerLink (decoderPreparation before) = start.place.code + 106#64
  written : (decoderPreparation before).mem = storeStack start.place before.mem (decoderSlots start n used)

private theorem decoder_store_read {start : Invocation} (entry : Entry start) (memory : Mem) (n used : Nat) :
    let after := storeStack start.place memory (decoderSlots start n used)
    after.readSize .q (start.place.slot 8) = start.place.input.base + BitVec.ofNat 64 used ∧
    after.readSize .q (start.place.slot 16) = inputCount start - BitVec.ofNat 64 used ∧
    after.readSize .q (start.place.slot 24) = start.place.output + 24#64 ∧
    after.readSize .q (start.place.slot 32) = BitVec.ofNat 64 n ∧
    after.readSize .q (start.place.slot 0) = start.place.code + 106#64 := by
  let writes := decoderSlots start n used
  have lookup (prior suffix : List (Nat × Val)) (offset : Nat) (value : Val)
      (cut : writes = prior ++ (offset, value) :: suffix) (within : offset + 8 ≤ 56)
      (apart : ∀ row ∈ suffix, offset + 8 ≤ row.1 ∨ row.1 + 8 ≤ offset) :
      (storeStack start.place memory writes).readSize .q (start.place.slot offset) = value := by
    let preceding := storeStack start.place memory prior
    have tail : ∀ row ∈ suffix, row.1 + 8 ≤ 56 := by
      intro row present
      exact decoder_slot_bounds start n used row (by
        rw [show decoderSlots start n used = writes from rfl, cut]
        exact List.mem_append.mpr (.inr (List.mem_cons_of_mem _ present)))
    rw [cut]
    simp only [storeStack, List.foldl_append, List.foldl_cons]
    change (storeStack start.place (preceding.writeSize .q (start.place.slot offset) value) suffix).readSize .q
      (start.place.slot offset) = value
    rw [readStackAcross entry _ within suffix tail apart]
    exact readSize_writeSize_q _ _ _
  let a := (8, start.place.input.base + BitVec.ofNat 64 used)
  let b := (16, inputCount start - BitVec.ofNat 64 used)
  let c := (24, start.place.output + 24#64)
  let d := (32, BitVec.ofNat 64 n)
  let e := (0, start.place.code + 106#64)
  refine ⟨lookup [] [b,c,d,e] 8 a.2 rfl (by decide) ?_,
    lookup [a] [c,d,e] 16 b.2 rfl (by decide) ?_,
    lookup [a,b] [d,e] 24 c.2 rfl (by decide) ?_,
    lookup [a,b,c] [e] 32 d.2 rfl (by decide) ?_,
    lookup [a,b,c,d] [] 0 e.2 rfl (by decide) (by simp)⟩
  all_goals intro row present
  all_goals simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  · rcases present with rfl | rfl | rfl | rfl <;> simp [b,c,d,e]
  · rcases present with rfl | rfl | rfl <;> simp [c,d,e]
  · rcases present with rfl | rfl <;> simp [d,e]
  · rcases present with rfl <;> simp [e]

set_option maxHeartbeats 2400000 in
theorem decoder_layout {start : Invocation} {reader : CallState} {before : Cpu} {n used : Nat}
    (entry : Entry start) (ready : GuardReady start reader before n used)
    (parsed : SnappyReference.readLength start.place.bytes = some (n, used))
    (reference : Snappy.ReadLength.X86_64.callReference (readerStart start) reader) :
    DecoderLayout start before n used := by
  have target : before.rip + 0xfffffffffffff8da#64 = decoderBase start.place.code := by
    rw [ready.pc, decoder_enter_address]
  have canonicalTarget : canonical (decoderBase start.place.code) = true := by
    simpa using entry.layout.decoderValid.2 0 (by change 0 < 385; decide)
  have machine := decoder_preparation_effect before ready.running _ target canonicalTarget
  dsimp only at machine
  obtain ⟨live, pc, stack, rdi, rsi, rbx, mem⟩ := machine
  have frame : before.regs.rsp - 8#64 = start.place.frame := by
    rw [ready.stack]
    simp [Placement.slot, BitVec.sub_eq_add_neg, BitVec.add_assoc]
  have ret : before.rip + 36#64 = start.place.code + 106#64 := by
    rw [ready.pc, BitVec.add_assoc]
    rfl
  have words := reader_input_words entry reference
  have readPointer : before.mem.readSize .q (start.place.slot 8) = start.place.input.base :=
    ready.memory.symm ▸ words.1
  have readCount : before.mem.readSize .q (start.place.slot 16) = inputCount start :=
    ready.memory.symm ▸ words.2
  have memory : (decoderPreparation before).mem = storeStack start.place before.mem (decoderSlots start n used) := by
    rw [mem]
    unfold decoderWrites
    rw [frame, ret, ready.stack, ready.destination, ready.declared, ready.consumed, readPointer,
      slot_add start.place 8 8, slot_add start.place 8 16, slot_add start.place 8 24]
    dsimp only
    rw [readOtherWord _ (stack_word_apart entry (a := 16) (b := 8) (by decide) (by decide) (by decide)), readCount]
    simp [storeStack, decoderSlots, Placement.slot]
  obtain ⟨initialPointer, initialSize, destPointer, destSize, linkWord⟩ := decoder_store_read entry before.mem n used
  have source : sourceHeader (decoderPreparation before) = start.place.slot 8 := rdi.trans ready.stack
  have destination : outputHeader (decoderPreparation before) = start.place.slot 24 := by
    rw [show outputHeader (decoderPreparation before) = _ from rsi, ready.stack, slot_add start.place 8 16]
  refine ⟨live, pc, stack.trans frame, source, destination, rbx.trans ready.destination, ?_, ?_, ?_, ?_, ?_, memory⟩
  · unfold sourceBase
    rw [source, memory]
    exact initialPointer
  · unfold sourceSize
    rw [source]
    change ((decoderPreparation before).mem.readSize .q (start.place.slot 8 + 8#64)).toNat = _
    rw [slot_add start.place 8 8, memory, initialSize]
    have bounds := Snappy.ReadLength.reference_result_invariants parsed
    have sizeEq : (BitVec.ofNat 64 used).toNat = used := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have count : (inputCount start).toNat = start.place.bytes.length := entry.count
    have enough : (BitVec.ofNat 64 used).toNat ≤ (inputCount start).toNat := by
      rw [sizeEq, count]
      exact bounds.2.2.2
    rw [BitVec.toNat_sub_of_le enough, count, sizeEq]
  · unfold outputBase
    rw [destination, memory]
    exact destPointer
  · unfold outputSize
    rw [destination]
    change ((decoderPreparation before).mem.readSize .q (start.place.slot 24 + 8#64)).toNat = _
    rw [slot_add start.place 24 8, memory, destSize]
    have bounds := (Snappy.ReadLength.reference_result_invariants parsed).1
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  · unfold callerLink
    rw [stack, frame, memory]
    simpa [Placement.slot] using linkWord

end Snappy.Uncompress.X86_64

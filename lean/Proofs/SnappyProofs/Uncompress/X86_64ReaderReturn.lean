import SnappyProofs.Uncompress.X86_64ReadTransition

namespace Snappy.Uncompress.X86_64

open X86
open Snappy.ReadLength.X86_64 (CallState callReference callABI)
open Snappy.GetUncompressedLength.X86_64 (readOtherWord readSize_writeSize_q)

private theorem storeStack_append (place : Placement) (memory : Mem) (before after : List (Nat × Val)) :
    storeStack place memory (before ++ after) = storeStack place (storeStack place memory before) after := by
  simp [storeStack, List.foldl_append]

def readerWrites (start : Invocation) : List (Nat × Val) :=
  match SnappyReference.readLength start.place.bytes with
  | none => []
  | some (n, used) => [(24, BitVec.ofNat 64 n), (32, BitVec.ofNat 64 used)]

theorem readerWriteBounds (start : Invocation) : ∀ row ∈ readerWrites start, row.1 + 8 ≤ 56 := by
  intro row member
  unfold readerWrites at member
  split at member
  · cases member
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl <;> simp

def readerMemoryWrites (start : Invocation) : List (Nat × Val) := setupWrites start ++ readerWrites start

theorem returnedWriteBounds (start : Invocation) : ∀ row ∈ readerMemoryWrites start, row.1 + 8 ≤ 56 := by
  intro row member
  rcases List.mem_append.mp member with inSetup | inReader
  · exact setupBounds start row inSetup
  · exact readerWriteBounds start row inReader

theorem readerMemory {start : Invocation} {mid : CallState} (entry : Entry start)
    (result : callReference (readerStart start) mid) :
    mid.cpu.mem = storeStack start.place start.cpu.mem (readerMemoryWrites start) := by
  cases oracle : SnappyReference.readLength start.place.bytes with
  | none =>
    simp only [callReference, readerStart, readerState, oracle] at result
    rw [result.2]
    simpa only [readerStart, readerState, readerMemoryWrites, readerWrites, oracle, List.append_nil] using
      (setupWords entry).2.2.2.2.2.2
  | some record =>
    obtain ⟨n, used⟩ := record
    simp only [callReference, readerStart, readerState, oracle] at result
    rw [result.2]
    have initial := (setupWords entry).2.2.2.2.2.2
    change (readerPreparation start.cpu).mem = _ at initial
    change ((readerPreparation start.cpu).mem.writeSize .q (start.place.slot 24) _).writeSize .q
      (start.place.slot 24 + 8#64) _ = _
    rw [initial, readerMemoryWrites, storeStack_append, readerWrites, oracle, slot_add start.place 24 8]
    rfl

theorem readerKeepsAddresses {start : Invocation} {mid : CallState} (entry : Entry start)
    (abi : callABI (readerStart start) mid) :
    mid.cpu.regs.rsp = start.place.slot 8 ∧ mid.cpu.regs.rbx = start.place.output ∧
    mid.cpu.rip = start.place.code + 41#64 := by
  have savedFrame := congrArg (fun view => view.1) abi.1
  refine ⟨?_, savedFrame.trans (setupWords entry).2.2.2.2.2.1, ?_⟩
  · rw [abi.2.1, (setupWords entry).2.2.2.2.1]
    rfl
  · exact abi.2.2.trans (setupLocals entry).2.2

theorem readerKeepsImage {start : Invocation} {mid : CallState} (entry : Entry start)
    (result : callReference (readerStart start) mid) : ImageLoaded start.place.code mid.cpu.mem := by
  rw [readerMemory entry result]
  intro site member
  exact (image_after_stack entry (memory := start.cpu.mem) (returnedWriteBounds start) (r := start.place.wrapperCode)
    entry.layout.wrapperValid (entry.stackSeparate start.place.wrapperCode (by simp))
    site.offset site.bytes.length (siteFits site member).1).trans
      (entry.wrapperImage site member)

theorem readStackAcross {start : Invocation} (entry : Entry start) (memory : Mem)
    {offset : Nat} (fits : offset + 8 ≤ 56) (writes : List (Nat × Val))
    (bounded : ∀ row ∈ writes, row.1 + 8 ≤ 56)
    (separate : ∀ row ∈ writes, offset + 8 ≤ row.1 ∨ row.1 + 8 ≤ offset) :
    (storeStack start.place memory writes).readSize .q (start.place.slot offset) =
      memory.readSize .q (start.place.slot offset) := by
  induction writes generalizing memory with
  | nil => rfl
  | cons head rest ih =>
    rw [show storeStack start.place memory (head :: rest) =
      storeStack start.place (memory.writeSize .q (start.place.slot head.1) head.2) rest from rfl,
      ih _ (fun row h => bounded row (List.mem_cons_of_mem _ h)) (fun row h => separate row (List.mem_cons_of_mem _ h))]
    exact readOtherWord memory (stack_word_apart entry fits (bounded head List.mem_cons_self)
      (separate head List.mem_cons_self))

theorem returnWord {start : Invocation} {mid : CallState} (entry : Entry start)
    (result : callReference (readerStart start) mid) :
    mid.cpu.mem.readSize .q (start.place.slot 48) = returnAddress start := by
  rw [readerMemory entry result]
  exact readStackAcross entry _ (by decide) _ (returnedWriteBounds start) (fun row inside =>
    Or.inr (by unfold readerMemoryWrites at inside
               rcases List.mem_append.mp inside with setup | read
               · simp only [setupWrites, List.mem_cons, List.not_mem_nil, or_false] at setup
                 rcases setup with rfl | rfl | rfl | rfl <;> simp
               · unfold readerWrites at read
                 split at read
                 · cases read
                 · simp only [List.mem_cons, List.not_mem_nil, or_false] at read
                   rcases read with rfl | rfl <;> simp))

private theorem setupSavedWord {start : Invocation} (entry : Entry start) :
    (storeStack start.place start.cpu.mem (setupWrites start)).readSize .q (start.place.slot 40) =
      start.cpu.regs.rbx := by
  let saved := start.cpu.mem.writeSize .q (start.place.slot 40) start.cpu.regs.rbx
  let pointer := saved.writeSize .q (start.place.slot 8) start.place.input.base
  let count := pointer.writeSize .q (start.place.slot 16) (inputCount start)
  let all := count.writeSize .q (start.place.slot 0) (start.place.code + 41#64)
  have stored : storeStack start.place start.cpu.mem (setupWrites start) = all := rfl
  rw [stored]
  calc
    all.readSize .q (start.place.slot 40) = count.readSize .q (start.place.slot 40) :=
      readOtherWord count (stack_word_apart entry (a := 40) (b := 0) (by decide) (by decide) (by decide))
    _ = pointer.readSize .q (start.place.slot 40) :=
      readOtherWord pointer (stack_word_apart entry (a := 40) (b := 16) (by decide) (by decide) (by decide))
    _ = saved.readSize .q (start.place.slot 40) :=
      readOtherWord saved (stack_word_apart entry (a := 40) (b := 8) (by decide) (by decide) (by decide))
    _ = start.cpu.regs.rbx := readSize_writeSize_q start.cpu.mem (start.place.slot 40) start.cpu.regs.rbx

theorem savedWord {start : Invocation} {mid : CallState} (entry : Entry start)
    (result : callReference (readerStart start) mid) :
    mid.cpu.mem.readSize .q (start.place.slot 40) = start.cpu.regs.rbx := by
  let original := storeStack start.place start.cpu.mem (setupWrites start)
  rw [readerMemory entry result, readerMemoryWrites, storeStack_append]
  change (storeStack start.place original (readerWrites start)).readSize .q (start.place.slot 40) = _
  have kept : (storeStack start.place original (readerWrites start)).readSize .q (start.place.slot 40) =
      original.readSize .q (start.place.slot 40) := by
    apply readStackAcross entry original (offset := 40) (by decide) _ (readerWriteBounds start)
    intro row member
    apply Or.inr
    unfold readerWrites at member
    split at member
    · cases member
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl <;> simp
  exact kept.trans (setupSavedWord entry)


theorem reader_input_words {start : Invocation} {mid : CallState} (entry : Entry start)
    (reference : callReference (readerStart start) mid) :
    mid.cpu.mem.readSize .q (start.place.slot 8) = start.place.input.base ∧
      mid.cpu.mem.readSize .q (start.place.slot 16) = inputCount start := by
  let prepared := storeStack start.place start.cpu.mem (setupWrites start)
  rw [readerMemory entry reference, readerMemoryWrites, storeStack_append]
  have spaced (offset : Nat) (small : offset ≤ 16) (row : Nat × Val)
      (written : row ∈ readerWrites start) : offset + 8 ≤ row.1 ∨ row.1 + 8 ≤ offset := by
    unfold readerWrites at written
    split at written
    · cases written
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at written
      rcases written with rfl | rfl <;> omega
  have first := readStackAcross entry prepared (offset := 8) (by decide) _
    (readerWriteBounds start) (spaced 8 (by decide))
  have second := readStackAcross entry prepared (offset := 16) (by decide) _
    (readerWriteBounds start) (spaced 16 (by decide))
  have initial := (setupWords entry).2.2.2.2.2.2
  have ⟨pointer, count, _⟩ := setupLocals entry
  rw [initial] at pointer count
  exact ⟨first.trans pointer, second.trans count⟩

theorem readerValues {start : Invocation} {mid : CallState} {n used : Nat} (entry : Entry start)
    (parsed : SnappyReference.readLength start.place.bytes = some (n, used))
    (reference : callReference (readerStart start) mid) :
    mid.cpu.regs.rax = 0#64 ∧
      mid.cpu.mem.readSize .q (start.place.slot 24) = BitVec.ofNat 64 n ∧
      mid.cpu.mem.readSize .q (start.place.slot 32) = BitVec.ofNat 64 used := by
  have result := reference
  simp only [callReference, readerStart, readerState, parsed] at result
  obtain ⟨status, memory⟩ := result
  refine ⟨status, ?_, ?_⟩
  · rw [memory]
    change (((readerPreparation start.cpu).mem.writeSize .q (start.place.slot 24) (BitVec.ofNat 64 n)).writeSize .q
      (start.place.slot 24 + 8#64) (BitVec.ofNat 64 used)).readSize .q (start.place.slot 24) = _
    rw [slot_add start.place 24 8]
    rw [readOtherWord _ (stack_word_apart entry (a := 24) (b := 32) (by decide) (by decide) (by decide))]
    exact readSize_writeSize_q _ _ _
  · rw [memory]
    change (((readerPreparation start.cpu).mem.writeSize .q (start.place.slot 24) (BitVec.ofNat 64 n)).writeSize .q
      (start.place.slot 24 + 8#64) (BitVec.ofNat 64 used)).readSize .q (start.place.slot 32) = _
    rw [slot_add start.place 24 8]
    exact readSize_writeSize_q _ _ _

end Snappy.Uncompress.X86_64

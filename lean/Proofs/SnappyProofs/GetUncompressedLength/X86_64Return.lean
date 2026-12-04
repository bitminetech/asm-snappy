import SnappyProofs.GetUncompressedLength.X86_64Invoke
import SnappyProofs.GetUncompressedLength.X86_64Reference

namespace Snappy.GetUncompressedLength.X86_64

open X86
open Snappy.ReadLength.X86_64 (CallState callReference callABI Region containsOffset distinctAddresses frameView readAfterStore)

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
    simp only [callReference, readerStart, oracle] at result
    rw [result.2]
    simpa only [readerStart, readerMemoryWrites, readerWrites, oracle, List.append_nil] using
      (setupWords entry).2.2.2.2.2.2
  | some record =>
    obtain ⟨n, used⟩ := record
    simp only [callReference, readerStart, oracle] at result
    rw [result.2]
    have initial := (setupWords entry).2.2.2.2.2.2
    change (beforeReadLength start.cpu).mem = _ at initial
    rw [initial, readerMemoryWrites, storeStack_append, readerWrites, oracle, stackAt_add start.place 24 8]
    rfl

theorem readerKeepsAddresses {start : Invocation} {mid : CallState} (entry : Entry start)
    (abi : callABI (readerStart start) mid) :
    mid.cpu.regs.rsp = start.place.stackAt 8 ∧ mid.cpu.regs.rbx = start.place.output.base ∧
    mid.cpu.rip = start.place.code + 41#64 := by
  have savedFrame := congrArg (fun view => view.1) abi.1
  refine ⟨?_, savedFrame.trans (setupWords entry).2.2.2.2.2.1, ?_⟩
  · rw [abi.2.1, (setupWords entry).2.2.2.2.1]
    rfl
  · exact abi.2.2.trans (setupLocals entry).2.2

theorem readerKeepsImage {start : Invocation} {mid : CallState} (entry : Entry start)
    (result : callReference (readerStart start) mid) : WrapperImage start.place.code mid.cpu.mem := by
  rw [readerMemory entry result]
  intro site member
  exact (imageBytesAfterStack entry (returnedWriteBounds start) (entry.valid start.place.wrapperCode (by simp))
    (entry.stackSeparate start.place.wrapperCode (by simp)) site (siteFits site member).1).trans
      (entry.wrapperImage site member)

private theorem readStackAcross {start : Invocation} (entry : Entry start) (memory : Mem)
    {offset : Nat} (fits : offset + 8 ≤ 56) (writes : List (Nat × Val))
    (bounded : ∀ row ∈ writes, row.1 + 8 ≤ 56)
    (separate : ∀ row ∈ writes, offset + 8 ≤ row.1 ∨ row.1 + 8 ≤ offset) :
    (storeStack start.place memory writes).readSize .q (start.place.stackAt offset) =
      memory.readSize .q (start.place.stackAt offset) := by
  induction writes generalizing memory with
  | nil => rfl
  | cons head rest ih =>
    rw [show storeStack start.place memory (head :: rest) =
      storeStack start.place (memory.writeSize .q (start.place.stackAt head.1) head.2) rest from rfl,
      ih _ (fun row h => bounded row (List.mem_cons_of_mem _ h)) (fun row h => separate row (List.mem_cons_of_mem _ h))]
    exact readOtherWord memory (stackWordsDisjoint entry fits (bounded head List.mem_cons_self)
      (separate head List.mem_cons_self))

theorem returnWord {start : Invocation} {mid : CallState} (entry : Entry start)
    (result : callReference (readerStart start) mid) :
    mid.cpu.mem.readSize .q (start.place.stackAt 48) = returnAddress start := by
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
    (storeStack start.place start.cpu.mem (setupWrites start)).readSize .q (start.place.stackAt 40) =
      start.cpu.regs.rbx := by
  let saved := start.cpu.mem.writeSize .q (start.place.stackAt 40) start.cpu.regs.rbx
  let pointer := saved.writeSize .q (start.place.stackAt 8) start.place.payload.base
  let count := pointer.writeSize .q (start.place.stackAt 16) (inputCount start)
  let all := count.writeSize .q (start.place.stackAt 0) (start.place.code + 41#64)
  have stored : storeStack start.place start.cpu.mem (setupWrites start) = all := rfl
  rw [stored]
  calc
    all.readSize .q (start.place.stackAt 40) = count.readSize .q (start.place.stackAt 40) :=
      readOtherWord count (stackWordsDisjoint entry (left := 40) (right := 0) (by decide) (by decide) (by decide))
    _ = pointer.readSize .q (start.place.stackAt 40) :=
      readOtherWord pointer (stackWordsDisjoint entry (left := 40) (right := 16) (by decide) (by decide) (by decide))
    _ = saved.readSize .q (start.place.stackAt 40) :=
      readOtherWord saved (stackWordsDisjoint entry (left := 40) (right := 8) (by decide) (by decide) (by decide))
    _ = start.cpu.regs.rbx := readSize_writeSize_q start.cpu.mem (start.place.stackAt 40) start.cpu.regs.rbx

theorem savedWord {start : Invocation} {mid : CallState} (entry : Entry start)
    (result : callReference (readerStart start) mid) :
    mid.cpu.mem.readSize .q (start.place.stackAt 40) = start.cpu.regs.rbx := by
  let original := storeStack start.place start.cpu.mem (setupWrites start)
  rw [readerMemory entry result, readerMemoryWrites, storeStack_append]
  change (storeStack start.place original (readerWrites start)).readSize .q (start.place.stackAt 40) = _
  have kept : (storeStack start.place original (readerWrites start)).readSize .q (start.place.stackAt 40) =
      original.readSize .q (start.place.stackAt 40) := by
    apply readStackAcross entry original (offset := 40) (by decide) _ (readerWriteBounds start)
    intro row member
    apply Or.inr
    unfold readerWrites at member
    split at member
    · cases member
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl <;> simp
  exact kept.trans (setupSavedWord entry)

theorem readerValue {start : Invocation} {mid : CallState} (entry : Entry start)
    (result : callReference (readerStart start) mid) (abi : callABI (readerStart start) mid) :
    ReadLengthResult ⟨start.place.bytes.toArray⟩ mid.cpu := by
  have len := (readerKeepsAddresses entry abi).1
  unfold ReadLengthResult
  simp only [EthLib.Base.toList_eq_data_toList]
  cases decoded : SnappyReference.readLength start.place.bytes with
  | none =>
    simp only [callReference, readerStart, decoded] at result
    exact result.1
  | some pair =>
    obtain ⟨n, used⟩ := pair
    simp only [callReference, readerStart, decoded] at result
    refine ⟨result.1, ?_⟩
    rw [len, stackAt_add start.place 8 16, result.2, stackAt_add start.place 24 8]
    exact (readOtherWord _ (stackWordsDisjoint entry (left := 24) (right := 32)
      (by decide) (by decide) (by decide))).trans (readSize_writeSize_q _ _ _)

def finishInvocation (start : Invocation) (mid : CallState) : Invocation :=
  ⟨start.place, start.grants, afterReadLength mid.cpu⟩

theorem outputWordDisjoint {start : Invocation} (entry : Entry start) {offset : Nat}
    (fits : offset + 8 ≤ 56) : WordDisjoint (start.place.stackAt offset) start.place.output.base := by
  have valid := entry.valid start.place.output (by simp)
  have output8 : start.place.output.contains start.place.output.base 8 := by
    simpa using containsOffset valid (offset := 0) entry.outputSize (by decide)
  have different := wordOutsideStack entry valid output8 (entry.stackSeparate start.place.output (by simp)) fits
  exact fun i hi j hj equal => different j hj i hi equal.symm

theorem resultArguments {start : Invocation} {mid : CallState} (entry : Entry start)
    (result : callReference (readerStart start) mid) (abi : callABI (readerStart start) mid) :
    canonical (mid.cpu.rip + 13#64) = true ∧
    canonical (mid.cpu.mem.readSize .q (mid.cpu.regs.rsp + 40#64)) = true ∧
    WordDisjoint (mid.cpu.regs.rsp + 32#64) mid.cpu.regs.rbx ∧
    WordDisjoint (mid.cpu.regs.rsp + 40#64) mid.cpu.regs.rbx := by
  obtain ⟨sp, output, pc⟩ := readerKeepsAddresses entry abi
  rw [sp, output, pc, BitVec.add_assoc, stackAt_add start.place 8 32, stackAt_add start.place 8 40, returnWord entry result]
  exact ⟨(entry.valid start.place.wrapperCode (by simp)).2 54 (by change 54 < 60; decide), entry.returnCanonical,
    outputWordDisjoint entry (offset := 40) (by decide), outputWordDisjoint entry (offset := 48) (by decide)⟩

end Snappy.GetUncompressedLength.X86_64

import SnappyProofs.Uncompress.X86_64Prefix
import SnappyProofs.Uncompress.X86_64Stack

namespace Snappy.Uncompress.X86_64

open X86
open Snappy.ReadLength.X86_64 (Access containsOffset)
open Snappy.GetUncompressedLength.X86_64
  (prefixInstructions prefixOffsets prefixState prefixCases readOtherWord)

def inputCount (start : Invocation) : Val :=
  start.cpu.mem.readSize .q (start.place.header.base + 16#64)

def setupWrites (start : Invocation) : List (Nat × Val) :=
  [(40, start.cpu.regs.rbx), (8, start.place.input.base), (16, inputCount start), (0, start.place.code + 41#64)]

theorem setupBounds (start : Invocation) (word : Nat × Val) (included : word ∈ setupWrites start) :
    word.1 + 8 ≤ 56 := by
  simp only [setupWrites, List.mem_cons, List.not_mem_nil, or_false] at included
  rcases included with rfl | rfl | rfl | rfl <;> simp

theorem header_contains_word {s : Invocation} (entry : Entry s) {offset : Nat} (fits : offset + 8 ≤ 24) :
    s.place.header.contains (s.place.header.base + BitVec.ofNat 64 offset) 8 :=
  containsOffset entry.headerValid (by have size := entry.headerSize; omega) (by decide)

def prefixWrites (start : Invocation) (n : Nat) : List (Nat × Val) :=
  (setupWrites start).take (if n = 0 then 0 else if n < 6 then 1 else if n < 8 then 2 else 3)

private theorem prefixWriteBounds (start : Invocation) (n : Nat) :
    ∀ row ∈ prefixWrites start n, row.1 + 8 ≤ 56 := by
  intro row member
  exact setupBounds start row (List.mem_of_mem_take member)

private theorem prefixAdvance (s : Cpu) (i : Fin 11) :
    prefixState s (i.val + 1) = step prefixInstructions[i.val]! (prefixState s i.val) := by
  have inList : i.val < prefixInstructions.length := i.isLt
  unfold prefixState
  rw [List.take_succ_eq_append_getElem inList, List.foldl_append, getElem!_pos prefixInstructions i.val inList] <;> rfl

theorem prefixCases (i : Fin 11) :
    i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 ∨ i.val = 4 ∨ i.val = 5 ∨
    i.val = 6 ∨ i.val = 7 ∨ i.val = 8 ∨ i.val = 9 ∨ i.val = 10 := by
  have bound := i.isLt
  omega

def PrefixSnapshot (start : Invocation) (index : Nat) (cpu : Cpu) : Prop :=
  cpu.ms = none ∧ cpu.rip = start.place.code + BitVec.ofNat 64 prefixOffsets[index]! ∧
  cpu.regs.rdi = (if index < 9 then start.place.header.base else start.place.slot 8) ∧
  cpu.regs.rsp = start.place.slot (if index = 0 then 48 else if index = 1 then 40 else 8) ∧
  cpu.mem = storeStack start.place start.cpu.mem (prefixWrites start index)

private def PrefixValue (start : Invocation) (n : Nat) (s : Cpu) : Prop :=
  match n with
  | 0 => s.regs.rbx = start.cpu.regs.rbx
  | 4 => s.regs.rax = start.cpu.mem.readSize .q (start.place.header.base + 8#64)
  | 5 => s.regs.rax = start.place.input.base
  | 7 => s.regs.rax = inputCount start
  | _ => True

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem prefixNext {start : Invocation} (entry : Entry start) {n : Nat} (more : n < 10) {s : Cpu}
    (snapshot : PrefixSnapshot start n s) (value : PrefixValue start n s) :
    PrefixSnapshot start (n + 1) (step prefixInstructions[n]! s) ∧
    PrefixValue start (n + 1) (step prefixInstructions[n]! s) := by
  have headerValid := entry.headerValid
  have apart := entry.stackSeparate start.place.header (by simp)
  have header8 := header_contains_word entry (offset := 8) (by decide)
  have header16 := header_contains_word entry (offset := 16) (by decide)
  have offsetKept := readOtherWord start.cpu.mem (value := start.cpu.regs.rbx)
    (word_separate_from_stack entry headerValid header8 apart (offset := 40) (by decide))
  let saved := start.cpu.mem.writeSize .q (start.place.slot 40) start.cpu.regs.rbx
  have countKept := readOtherWord saved (value := start.place.input.base)
    (word_separate_from_stack entry headerValid header16 apart (offset := 8) (by decide))
  have countOriginal := readOtherWord start.cpu.mem (value := start.cpu.regs.rbx)
    (word_separate_from_stack entry headerValid header16 apart (offset := 40) (by decide))
  dsimp only [saved] at countKept
  have payload := entry.payloadOffset
  rw [BitVec.add_comm start.place.header.base] at payload
  obtain ⟨running, pc, header, stack, initialMem⟩ := snapshot
  have cases : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9 := by omega
  rcases cases with k | k | k | k | k | k | k | k | k | k <;> subst n <;>
    simp [PrefixSnapshot, PrefixValue, prefixInstructions, prefixOffsets, prefixWrites, setupWrites,
      storeStack, step, Cpu.stopped, running,
      wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.writeOperand, Cpu.push, Cpu.getReg, Cpu.setReg,
      Cpu.setFlags, Cpu.setRip, Cpu.readMem, Cpu.writeMem, Value.writeView, Flags.addResult, Flags.subResult,
      Regs.get, Regs.set, Ea.addr, Ea.offset, Size.bytes, BitVec.sub_eq_add_neg,
      Placement.slot, inputCount] at *
  all_goals simp_all [BitVec.add_assoc]

private theorem prefixSummaries {start : Invocation} (entry : Entry start) (n : Nat) (range : n < 11) :
    PrefixSnapshot start n (prefixState start.cpu n) ∧ PrefixValue start n (prefixState start.cpu n) := by
  induction n with
  | zero => exact ⟨⟨entry.running, by simpa [prefixOffsets, prefixState] using entry.pc,
      entry.headerArg, entry.stackArg, rfl⟩, rfl⟩
  | succ n ih =>
    have located : n < 11 := by omega
    have ⟨snapshot, value⟩ := ih located
    rw [prefixAdvance start.cpu ⟨n, located⟩]
    exact prefixNext entry (by omega) snapshot value

theorem prefixSnapshot {start : Invocation} (entry : Entry start) (i : Fin 11) :
    PrefixSnapshot start i.val (prefixState start.cpu i.val) :=
  (prefixSummaries entry i.val i.isLt).1

def firstInstruction (index : Nat) : Instr :=
  if index < 10 then prefixInstructions[index]! else readerCall

def prefixEvents (p : Placement) (i : Nat) : List Access :=
  [⟨.fetch, p.code + BitVec.ofNat 64 prefixOffsets[i]!, (firstInstruction i).len⟩] ++
  match i with
  | 0 => [⟨.write, p.slot 40, 8⟩]
  | 3 => [⟨.read, p.header.base + 8#64, 8⟩]
  | 5 => [⟨.write, p.slot 8, 8⟩]
  | 6 => [⟨.read, p.header.base + 16#64, 8⟩]
  | 7 => [⟨.write, p.slot 16, 8⟩]
  | 10 => [⟨.write, p.slot 0, 8⟩]
  | _ => []

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private theorem prefixObserved {start : Invocation} (i : Fin 11) (cpu : Cpu)
    (snapshot : PrefixSnapshot start i.val cpu) :
    observes (firstInstruction i.val) (firstInstruction i.val).len cpu = prefixEvents start.place i.val := by
  obtain ⟨_, pc, header, stack, _⟩ := snapshot
  unfold observes Snappy.GetUncompressedLength.X86_64.observes
  rcases prefixCases i with h | h | h | h | h | h | h | h | h | h | h <;>
    simp_all [prefixEvents, firstInstruction, readerCall, prefixInstructions, Snappy.ReadLength.X86_64.instrAccesses,
      prefixOffsets, Ea.addr, Ea.offset, Regs.get, Size.bytes,
      Placement.slot, BitVec.sub_eq_add_neg, BitVec.add_assoc]


theorem prefixRetires {start : Invocation} (entry : Entry start) (i : Fin 10) :
    Retires start.place.code (prefixEvents start.place i.val)
      (prefixState start.cpu i.val) (prefixState start.cpu (i.val + 1)) := by
  have summary := prefixSnapshot entry ⟨i.val, by omega⟩
  have viewed := prefixObserved ⟨i.val, by omega⟩ _ summary
  have obs : observes prefixInstructions[i.val]! prefixInstructions[i.val]!.len (prefixState start.cpu i.val) =
      prefixEvents start.place i.val := by
    simpa only [firstInstruction, ite_eq_left i.isLt] using viewed
  obtain ⟨live, pc, _, _, memory⟩ := summary
  have image : ImageLoaded start.place.code (prefixState start.cpu i.val).mem := by
    rw [memory]
    intro site listed
    have fixed := image_after_stack entry (memory := start.cpu.mem) (prefixWriteBounds start i.val)
      entry.layout.wrapperValid (entry.stackSeparate start.place.wrapperCode (by simp))
      site.offset site.bytes.length (siteFits site listed).1
    exact fixed.trans (entry.wrapperImage site listed)
  have nextLive := (prefixSnapshot entry ⟨i.val + 1, by omega⟩).1
  rw [← obs]
  exact retireAt (prefix_sites i) image pc live nextLive (prefixAdvance start.cpu ⟨i.val, by omega⟩).symm

end Snappy.Uncompress.X86_64

import SnappyProofs.GetUncompressedLength.X86_64Invoke

namespace Snappy.GetUncompressedLength.X86_64

open X86
open Snappy.ReadLength.X86_64 (Access Site)

def prefixInstructions : List Instr :=
  [⟨.push .q (.reg .rbx), 1⟩,
   ⟨.bin .sub .q (.reg .rsp) (.imm 32), 4⟩,
   ⟨.mov .q (.reg .rbx) (.reg .rsi), 3⟩,
   ⟨.mov .q (.reg .rax) (.mem {base := some .rdi, disp := 8}), 4⟩,
   ⟨.bin .add .q (.reg .rax) (.reg .rdi), 3⟩,
   ⟨.mov .q (.mem {base := some .rsp}) (.reg .rax), 4⟩,
   ⟨.mov .q (.reg .rax) (.mem {base := some .rdi, disp := 16}), 4⟩,
   ⟨.mov .q (.mem {base := some .rsp, disp := 8}) (.reg .rax), 5⟩,
   ⟨.mov .q (.reg .rdi) (.reg .rsp), 3⟩,
   ⟨.lea .q .rsi {base := some .rsp, disp := 16}, 5⟩,
   ⟨.call (.rel 0xfffffffffffff8e7), 5⟩]

def prefixOffsets : List Nat := [0, 1, 5, 8, 12, 15, 19, 23, 28, 31, 36]

def prefixState (s : Cpu) (n : Nat) : Cpu := (prefixInstructions.take n).foldl (fun c i => step i c) s

theorem prefix_end (s : Cpu) : prefixState s 11 = beforeReadLength s := rfl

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
  cpu.regs.rdi = (if index < 9 then start.place.header.base else start.place.stackAt 8) ∧
  cpu.regs.rsp = start.place.stackAt (if index = 0 then 48 else if index = 1 then 40 else 8) ∧
  cpu.mem = storeStack start.place start.cpu.mem (prefixWrites start index)

private def PrefixValue (start : Invocation) (n : Nat) (s : Cpu) : Prop :=
  match n with
  | 0 => s.regs.rbx = start.cpu.regs.rbx
  | 4 => s.regs.rax = start.cpu.mem.readSize .q (start.place.header.base + 8#64)
  | 5 => s.regs.rax = start.place.payload.base
  | 7 => s.regs.rax = inputCount start
  | _ => True

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem prefixNext {start : Invocation} (entry : Entry start) {n : Nat} (more : n < 10) {s : Cpu}
    (snapshot : PrefixSnapshot start n s) (value : PrefixValue start n s) :
    PrefixSnapshot start (n + 1) (step prefixInstructions[n]! s) ∧
    PrefixValue start (n + 1) (step prefixInstructions[n]! s) := by
  have headerValid := entry.valid start.place.header (by simp)
  have apart := entry.stackSeparate start.place.header (by simp)
  have header8 := headerWord entry (offset := 8) (by decide)
  have header16 := headerWord entry (offset := 16) (by decide)
  have offsetKept := readOtherWord start.cpu.mem (value := start.cpu.regs.rbx)
    (wordOutsideStack entry headerValid header8 apart (offset := 40) (by decide))
  let saved := start.cpu.mem.writeSize .q (start.place.stackAt 40) start.cpu.regs.rbx
  have countKept := readOtherWord saved (value := start.place.payload.base)
    (wordOutsideStack entry headerValid header16 apart (offset := 8) (by decide))
  have countOriginal := readOtherWord start.cpu.mem (value := start.cpu.regs.rbx)
    (wordOutsideStack entry headerValid header16 apart (offset := 40) (by decide))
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
      Placement.stackAt, inputCount] at *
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

def prefixSite (index : Nat) : Site :=
  (sites[index]?).getD ⟨0, [], ⟨.ret, 1⟩⟩

private theorem checkedPrefixSite : ∀ i : Fin 11,
    (prefixSite i.val).offset = prefixOffsets[i.val]! ∧ siteAt (prefixSite i.val).offset = some (prefixSite i.val) ∧
    (prefixSite i.val).instruction = prefixInstructions[i.val]! ∧
    (prefixSite i.val).bytes.length = prefixInstructions[i.val]!.len := by
  decide +kernel

def prefixEvents (p : Placement) (i : Nat) : List Access :=
  [⟨.fetch, p.code + BitVec.ofNat 64 prefixOffsets[i]!, prefixInstructions[i]!.len⟩] ++
  match i with
  | 0 => [⟨.write, p.stackAt 40, 8⟩]
  | 3 => [⟨.read, p.header.base + 8#64, 8⟩]
  | 5 => [⟨.write, p.stackAt 8, 8⟩]
  | 6 => [⟨.read, p.header.base + 16#64, 8⟩]
  | 7 => [⟨.write, p.stackAt 16, 8⟩]
  | 10 => [⟨.write, p.stackAt 0, 8⟩]
  | _ => []

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private theorem prefixObserved {start : Invocation} (i : Fin 11) (cpu : Cpu)
    (snapshot : PrefixSnapshot start i.val cpu) : wrapperAccesses (prefixSite i.val) cpu = prefixEvents start.place i.val := by
  obtain ⟨_, pc, header, stack, _⟩ := snapshot
  obtain ⟨_, _, instr, width⟩ := checkedPrefixSite i
  simp only [wrapperAccesses, instr, width, observes]
  rcases prefixCases i with h | h | h | h | h | h | h | h | h | h | h <;>
    simp_all [prefixEvents, prefixInstructions, Snappy.ReadLength.X86_64.instrAccesses,
      prefixOffsets, Ea.addr, Ea.offset, Regs.get, Size.bytes,
      Placement.stackAt, BitVec.sub_eq_add_neg, BitVec.add_assoc]

theorem prefixRetires {start : Invocation} (entry : Entry start) (index : Fin 11) :
    Retires start.place.code start.place.readerCode.base (prefixEvents start.place index.val)
      (prefixState start.cpu index.val) (prefixState start.cpu (index.val + 1)) := by
  let site := prefixSite index.val
  obtain ⟨offset, located, decoded, _⟩ := checkedPrefixSite index
  have snapshot := prefixSnapshot entry index
  have observed : wrapperAccesses site (prefixState start.cpu index.val) = prefixEvents start.place index.val :=
    prefixObserved index _ snapshot
  obtain ⟨nowLive, pc, _, _, memory⟩ := snapshot
  have image : WrapperImage start.place.code (prefixState start.cpu index.val).mem := by
    rw [memory]
    intro atSite listed
    have fixed := imageBytesAfterStack entry (prefixWriteBounds start index.val)
      (entry.valid start.place.wrapperCode (by simp)) (entry.stackSeparate start.place.wrapperCode (by simp))
      atSite (siteFits atSite listed).1
    exact fixed.trans (entry.wrapperImage atSite listed)
  have small : site.offset < 2 ^ 64 := by
    have room := siteFits site (List.mem_of_find?_eq_some located)
    omega
  have fetched : fetch start.place.code (prefixState start.cpu index.val) = some site :=
    fetched_at located image (by rwa [offset]) small
  have nextLive : (prefixState start.cpu (index.val + 1)).ms = none := by
    by_cases more : index.val + 1 < 11
    · exact (prefixSnapshot entry ⟨index.val + 1, more⟩).1
    · have last : index.val + 1 = 11 := by have bound := index.isLt; omega
      rw [last, prefix_end]
      exact (setupWords entry).1
  refine ⟨⟨site.instruction, ?_, ?_⟩, nowLive, nextLive⟩
  · simp only [linkedFetch, fetched, observed]
  · rw [decoded, prefixAdvance]

theorem prefixReplay {start : Invocation} (entry : Entry start) :
    Path start.place.code start.place.readerCode.base ((List.range' 0 11).map (prefixEvents start.place))
      start.cpu (readerStart start).cpu := by
  have replay (fuel cursor : Nat) (finish : cursor + fuel = 11) :
      Path start.place.code start.place.readerCode.base
        ((List.range' cursor fuel).map (prefixEvents start.place))
        (prefixState start.cpu cursor) (prefixState start.cpu 11) := by
    induction fuel generalizing cursor with
    | zero =>
      have last : cursor = 11 := by omega
      subst cursor
      exact .done _
    | succ fuel ih =>
      have within : cursor < 11 := by omega
      rw [List.range'_succ, List.map_cons]
      exact .step (prefixRetires entry ⟨cursor, within⟩) (ih (cursor + 1) (by omega))
  have total := replay 11 0 rfl
  rw [prefix_end] at total
  exact total

end Snappy.GetUncompressedLength.X86_64

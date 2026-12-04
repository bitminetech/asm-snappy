import SnappyProofs.Uncompress.X86_64DecoderEntry

namespace Snappy.Uncompress.X86_64

open X86
open Snappy.ReadLength.X86_64 (Access CallState)
open Snappy.GetUncompressedLength.X86_64 (readOtherWord)

def decoderInstructions : List (Nat × Instr) :=
  [(70, advanceInput), (74, shrinkInput), (79, locateOutput), (83, storeOutputBase),
   (88, storeOutputSize), (93, setSourceSpan), (96, setOutputSpan), (101, decoderCall)]

def decoderStep (i : Nat) : Instr := decoderInstructions[i]!.2
def decoderPC (i : Nat) : Nat := decoderInstructions[i]!.1

def decoderPrefix (cpu : Cpu) (count : Nat) : Cpu :=
  (decoderInstructions.take count).foldl (fun state pair => step pair.2 state) cpu

def preparationTrace (cpu : Cpu) : List (List Access) :=
  (List.range 8).map (fun i => observes (decoderStep i) (decoderStep i).len (decoderPrefix cpu i))

private theorem prefix_advance (cpu : Cpu) (i : Nat) (within : i < 8) :
    decoderPrefix cpu (i + 1) = step (decoderStep i) (decoderPrefix cpu i) := by
  unfold decoderPrefix decoderStep
  have fits : i < decoderInstructions.length := within
  rw [List.take_succ_eq_append_getElem fits, List.foldl_append, getElem!_pos decoderInstructions i fits]
  rfl

private theorem prefix_end (cpu : Cpu) : decoderPrefix cpu 8 = decoderPreparation cpu := rfl

private theorem preparation_sites (i : Fin 8) : CheckedSite (decoderPC i.val) (decoderStep i.val) := by
  have allSites : ∀ k : Fin 8, CheckedSite (decoderPC k.val) (decoderStep k.val) := by
    decide +kernel
  exact allSites i

def decoderPartialWrites (start : Invocation) (n used stage : Nat) : List (Nat × Val) :=
  (decoderSlots start n used).take (if stage ≤ 2 then stage else if stage ≤ 5 then stage - 1 else 4)

structure PrepareSnapshot (start : Invocation) (before : Cpu) (n used stage : Nat) : Prop where
  running : (decoderPrefix before stage).ms = none
  pc : (decoderPrefix before stage).rip = start.place.code + BitVec.ofNat 64 (decoderPC stage)
  stack : (decoderPrefix before stage).regs.rsp = start.place.slot 8
  memory : (decoderPrefix before stage).mem = storeStack start.place before.mem (decoderPartialWrites start n used stage)

set_option maxHeartbeats 2700000 in
theorem prepare_snapshot {s : Invocation} {reader : CallState} {before : Cpu} {n used : Nat}
    (entry : Entry s) (ready : GuardReady s reader before n used)
    (reference : Snappy.ReadLength.X86_64.callReference (readerStart s) reader)
    (i : Fin 8) : PrepareSnapshot s before n used i.val := by
  have input := reader_input_words entry reference
  have baseWord : before.mem.readSize .q (s.place.slot 8) = s.place.input.base :=
    ready.memory.symm ▸ input.1
  have countWord : before.mem.readSize .q (s.place.slot 16) = inputCount s :=
    ready.memory.symm ▸ input.2
  have keptCount := readOtherWord before.mem (value := s.place.input.base + BitVec.ofNat 64 used)
    (stack_word_apart entry (a := 16) (b := 8) (by decide) (by decide) (by decide))
  have slot16 : s.place.slot 8 + 8#64 = s.place.slot 16 := slot_add s.place 8 8
  have slot24 : s.place.slot 8 + 16#64 = s.place.slot 24 := slot_add s.place 8 16
  have slot32 : s.place.slot 8 + 24#64 = s.place.slot 32 := slot_add s.place 8 24
  have view0 : PrepareSnapshot s before n used 0 := ⟨ready.running, ready.pc, ready.stack, rfl⟩
  let c0 := decoderPrefix before 0
  have transition1 : decoderPrefix before 1 = step advanceInput c0 :=
    (prefix_advance before 0 (by decide))
  have direct1 := advanceInput_effect c0 view0.running
  have view1 : PrepareSnapshot s before n used 1 := by
    constructor
    · rw [transition1, direct1]
      exact view0.running
    · rw [transition1, direct1]
      change c0.rip + 4#64 = s.place.code + 74#64
      rw [show c0.rip = _ from view0.pc, BitVec.add_assoc]
      rfl
    · rw [transition1, direct1]
      exact view0.stack
    · rw [transition1, direct1]
      change before.mem.writeSize .q before.regs.rsp (before.mem.readSize .q before.regs.rsp + before.regs.rcx) = _
      rw [ready.stack, ready.consumed, baseWord]
      rfl
  have rcx1 : (decoderPrefix before 1).regs.rcx = BitVec.ofNat 64 used := by
    rw [transition1, direct1]
    exact ready.consumed
  have rax1 : (decoderPrefix before 1).regs.rax = BitVec.ofNat 64 n := by
    rw [transition1, direct1]
    exact ready.declared
  have out1 : (decoderPrefix before 1).regs.rbx = s.place.output := by
    rw [transition1, direct1]
    exact ready.destination
  let c1 := decoderPrefix before 1
  have transition2 : decoderPrefix before 2 = step shrinkInput c1 :=
    (prefix_advance before 1 (by decide))
  have direct2 := shrinkInput_effect c1 view1.running
  have view2 : PrepareSnapshot s before n used 2 := by
    constructor
    · rw [transition2, direct2]
      exact view1.running
    · rw [transition2, direct2]
      change c1.rip + 5#64 = s.place.code + 79#64
      rw [show c1.rip = _ from view1.pc, BitVec.add_assoc]
      rfl
    · rw [transition2, direct2]
      exact view1.stack
    · rw [transition2, direct2]
      change c1.mem.writeSize .q (c1.regs.rsp + 8#64)
        (c1.mem.readSize .q (c1.regs.rsp + 8#64) - c1.regs.rcx) = _
      rw [show c1.regs.rsp = _ from view1.stack, slot16, show c1.mem = _ from view1.memory, rcx1]
      change (before.mem.writeSize .q (s.place.slot 8) (s.place.input.base + BitVec.ofNat 64 used)).writeSize .q
        (s.place.slot 16) (((before.mem.writeSize .q (s.place.slot 8)
          (s.place.input.base + BitVec.ofNat 64 used)).readSize .q (s.place.slot 16)) - BitVec.ofNat 64 used) = _
      rw [keptCount, countWord]
      rfl
  have rax2 : (decoderPrefix before 2).regs.rax = BitVec.ofNat 64 n := by rw [transition2, direct2]; exact rax1
  have out2 : (decoderPrefix before 2).regs.rbx = s.place.output := by rw [transition2, direct2]; exact out1
  let c2 := decoderPrefix before 2
  have transition3 : decoderPrefix before 3 = step locateOutput c2 :=
    (prefix_advance before 2 (by decide))
  have direct3 := locateOutput_effect c2 view2.running
  have view3 : PrepareSnapshot s before n used 3 := by
    constructor
    · rw [transition3, direct3]
      exact view2.running
    · rw [transition3, direct3]
      change c2.rip + 4#64 = s.place.code + 83#64
      rw [show c2.rip = _ from view2.pc, BitVec.add_assoc]
      rfl
    · rw [transition3, direct3]
      exact view2.stack
    · rw [transition3, direct3]
      exact view2.memory
  have outBase : (decoderPrefix before 3).regs.rdx = s.place.output + 24#64 := by
    rw [transition3, direct3]
    change c2.regs.rbx + 24#64 = _
    rw [out2]
  have rax3 : (decoderPrefix before 3).regs.rax = BitVec.ofNat 64 n := by rw [transition3, direct3]; exact rax2
  let c3 := decoderPrefix before 3
  have transition4 : decoderPrefix before 4 = step storeOutputBase c3 :=
    (prefix_advance before 3 (by decide))
  have direct4 := storeOutputBase_effect c3 view3.running
  have view4 : PrepareSnapshot s before n used 4 := by
    constructor
    · rw [transition4, direct4]
      exact view3.running
    · rw [transition4, direct4]
      change c3.rip + 5#64 = s.place.code + 88#64
      rw [show c3.rip = _ from view3.pc, BitVec.add_assoc]
      rfl
    · rw [transition4, direct4]
      exact view3.stack
    · rw [transition4, direct4]
      change c3.mem.writeSize .q (c3.regs.rsp + 16#64) c3.regs.rdx = _
      rw [show c3.regs.rsp = _ from view3.stack, slot24, outBase, show c3.mem = _ from view3.memory]
      rfl
  have rax4 : (decoderPrefix before 4).regs.rax = BitVec.ofNat 64 n := by rw [transition4, direct4]; exact rax3
  let c4 := decoderPrefix before 4
  have transition5 : decoderPrefix before 5 = step storeOutputSize c4 :=
    (prefix_advance before 4 (by decide))
  have direct5 := storeOutputSize_effect c4 view4.running
  have view5 : PrepareSnapshot s before n used 5 := by
    constructor
    · rw [transition5, direct5]
      exact view4.running
    · rw [transition5, direct5]
      change c4.rip + 5#64 = s.place.code + 93#64
      rw [show c4.rip = _ from view4.pc, BitVec.add_assoc]
      rfl
    · rw [transition5, direct5]
      exact view4.stack
    · rw [transition5, direct5]
      change c4.mem.writeSize .q (c4.regs.rsp + 24#64) c4.regs.rax = _
      rw [show c4.regs.rsp = _ from view4.stack, slot32, rax4, show c4.mem = _ from view4.memory]
      rfl
  let c5 := decoderPrefix before 5
  have transition6 : decoderPrefix before 6 = step setSourceSpan c5 :=
    (prefix_advance before 5 (by decide))
  have direct6 := setSourceSpan_effect c5 view5.running
  have view6 : PrepareSnapshot s before n used 6 := by
    constructor
    · rw [transition6, direct6]
      exact view5.running
    · rw [transition6, direct6]
      change c5.rip + 3#64 = s.place.code + 96#64
      rw [show c5.rip = _ from view5.pc, BitVec.add_assoc]
      rfl
    · rw [transition6, direct6]
      exact view5.stack
    · rw [transition6, direct6]
      exact view5.memory
  let c6 := decoderPrefix before 6
  have transition7 : decoderPrefix before 7 = step setOutputSpan c6 :=
    (prefix_advance before 6 (by decide))
  have direct7 := setOutputSpan_effect c6 view6.running
  have view7 : PrepareSnapshot s before n used 7 := by
    constructor
    · rw [transition7, direct7]
      exact view6.running
    · rw [transition7, direct7]
      change c6.rip + 5#64 = s.place.code + 101#64
      rw [show c6.rip = _ from view6.pc, BitVec.add_assoc]
      rfl
    · rw [transition7, direct7]
      exact view6.stack
    · rw [transition7, direct7]
      exact view6.memory
  have selections : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 ∨
      i.val = 4 ∨ i.val = 5 ∨ i.val = 6 ∨ i.val = 7 := by
    have bound := i.isLt
    omega
  rcases selections with k | k | k | k | k | k | k | k <;> rw [k]
  · exact view0
  · exact view1
  · exact view2
  · exact view3
  · exact view4
  · exact view5
  · exact view6
  · exact view7

set_option maxHeartbeats 1600000 in
theorem replay_prepare_decoder {s : Invocation} {reader : CallState} {before : Cpu} {n used : Nat}
    (entry : Entry s) (ready : GuardReady s reader before n used)
    (layout : DecoderLayout s before n used) (reference : Snappy.ReadLength.X86_64.callReference (readerStart s) reader) :
    Path s.place.code (preparationTrace before) before (decoderPreparation before) := by
  have advance (cursor fuel : Nat) (finish : cursor + fuel = 8) :
      Path s.place.code ((List.range' cursor fuel).map
        (fun i => observes (decoderStep i) (decoderStep i).len (decoderPrefix before i)))
        (decoderPrefix before cursor) (decoderPreparation before) := by
    induction fuel generalizing cursor with
    | zero =>
      have last : cursor = 8 := by omega
      subst cursor
      rw [prefix_end]
      exact .done _
    | succ rest ih =>
      have within : cursor < 8 := by omega
      have snapshot := prepare_snapshot entry ready reference ⟨cursor, within⟩
      have next : (decoderPrefix before (cursor + 1)).ms = none := by
        by_cases inside : cursor + 1 < 8
        · exact (prepare_snapshot entry ready reference ⟨cursor + 1, inside⟩).running
        · have done : cursor + 1 = 8 := by omega
          rw [done, prefix_end]
          exact layout.running
      have image : ImageLoaded s.place.code (decoderPrefix before cursor).mem := by
        rw [snapshot.memory, ready.memory]
        intro site loaded
        have bounded (row : Nat × Val) (member : row ∈ decoderPartialWrites s n used cursor) : row.1 + 8 ≤ 56 :=
          decoder_slot_bounds s n used row (List.mem_of_mem_take member)
        have memory := image_after_stack entry (memory := reader.cpu.mem) bounded (r := s.place.wrapperCode)
          entry.layout.wrapperValid (entry.stackSeparate _ (by simp)) site.offset site.bytes.length (siteFits site loaded).1
        exact memory.trans (readerKeepsImage entry reference site loaded)
      have run := retireAt (preparation_sites ⟨cursor, within⟩) image snapshot.pc snapshot.running next
        (prefix_advance before cursor within).symm
      rw [List.range'_succ, List.map_cons]
      exact .step run (ih (cursor+1) (by omega))
  simpa only [preparationTrace, List.range_eq_range', decoderPrefix, List.take_zero, List.foldl_nil] using advance 0 8 (by decide)

end Snappy.Uncompress.X86_64

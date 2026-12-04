import SnappyProofs.FrameCompress.X86_64Finish

namespace Snappy.FrameCompress.X86_64
open X86
open Snappy.ReadLength.X86_64 (Access)
open Snappy.CompressBlock.X86_64 (ContainsByte Extent world spanBytes)
open EthLib.Networking.Snappy (streamIdentifier)

def withCpu (s : Invocation) (cpu : Cpu) : Invocation := ⟨s.place, s.ram, cpu⟩

theorem prefix_cost (s : Invocation) : (prefixTrace s).length ≤ 32 := by
  unfold prefixTrace
  split
  · simp [bankTrace, headerTrace, scratchTrace]
  · by_cases h : s.place.outputCapacity < 24 <;>
      simp [h, bankTrace, headerTrace, scratchTrace, outputGateTrace]

theorem returned_abi {s : Invocation} {before after : Cpu} {trace : List Observation}
    (path : LinkedPath s.place.code s.cpu after trace) (done : Returned s before after) :
    abi s (withCpu s after) ∧ effects s (withCpu s after) := by
  have e := path.world
  exact ⟨⟨done.pc, done.stack, done.live, congrArg (fun p => p.2.2.2.2.2.1) e,
    done.rbx, done.rbp, done.r12, done.r13, done.r14, done.r15⟩,
    ⟨rfl, congrArg (fun p => p.2.2.1) e, congrArg (fun p => p.2.2.2.2.1) e,
      congrArg (fun p => p.2.2.2.1) e, congrArg Prod.fst e, congrArg (fun p => p.2.1) e⟩⟩

private theorem output_header_preserved {s : Invocation} {prepared opened processed shown : Cpu}
    {framed : List UInt8} {chunks : Nat} {trace : List Observation}
    (entry : Entry s) (start : SuccessfulStart s prepared opened)
    (loop : LoopDone s opened processed 0 34 framed chunks trace)
    (changed : Published s.place.code processed shown) :
    shown.mem.readSize .q s.place.target = s.cpu.mem.readSize .q s.place.target := by
  have range : 34 ≤ s.place.outputCapacity := by have := loop.capacity; omega
  apply Mem.readN_congr
  intro i hi
  change i < 8 at hi
  let a := targetAt s 0 + BitVec.ofNat 64 i
  have addr : a = targetAt s i := by unfold a; rw [target_add, Nat.zero_add]
  have output : s.place.output.contains a := ⟨i, by change _ < max s.place.outputCapacity 8; omega, addr⟩
  have original := start.scope a (by
    rintro (hit | set)
    · exact entry.separatedStack s.place.output (by simp) _ hit output
    · obtain ⟨j, hj, eq⟩ := set
      rw [addr, target_add] at eq
      have same := target_indices (by omega : i ≤ s.place.outputCapacity)
        (by omega : 24 + j ≤ s.place.outputCapacity) entry eq
      omega)
  have keep := preserved_target_range (offset := 0) (count := 8) entry loop (by decide) range i hi
  have last := publication_span changed loop.output a (by
    rintro ⟨j, hj, eq⟩
    rw [addr, target_add] at eq
    have same := target_indices (by omega : i ≤ s.place.outputCapacity)
      (by omega : 8 + j ≤ s.place.outputCapacity) entry eq
    omega)
  simpa [a, targetAt] using last.trans (keep.trans original)

private theorem retained_from_start {s : Invocation} {prepared opened processed shown : Cpu}
    {framed : List UInt8} {chunks : Nat} {trace : List Observation}
    (start : SuccessfulStart s prepared opened)
    (loop : LoopDone s opened processed 0 34 framed chunks trace)
    (changed : Published s.place.code processed shown) (address : Val) (outside : ¬writes s address) :
    shown.mem.read address = s.cpu.mem.read address := by
  have body := loop.capacity
  have noOut {offset length : Nat} (fit : offset + length ≤ s.place.outputCapacity) :
      ¬ContainsByte (targetAt s offset) length address := by
    intro hit
    have field : (slice ⟨s.place.target, s.place.outputCapacity⟩ offset length).contains address := hit
    exact outside (.inr (.inr (slice_contains fit field)))
  have noWork : ¬workRegion s address := by
    rintro (scratch | stack)
    · rw [workspace_width start.loop.scratchRoom] at scratch
      exact outside (.inr (.inl scratch))
    · exact outside (.inl (slice_contains (by change _ ≤ 152; decide) stack))
  have original := start.scope address (by
    rintro (stack | ident)
    · exact outside (.inl stack)
    · exact noOut (by omega : 24 + 10 ≤ s.place.outputCapacity) ident)
  exact (publication_span changed loop.output address (noOut (by omega : 8 + 16 ≤ s.place.outputCapacity))).trans
    ((loop.unchanged address noWork (noOut body)).trans original)

structure SuccessSchedule (s : Invocation) (finish : Cpu) (trace : List Observation) : Prop where
  observed : ∃ framed middle,
    LoopSchedule s 0 34 framed middle ∧
    bodySize (withCpu s finish) = (streamIdentifier ++ framed).length ∧
    bodyBytes (withCpu s finish) = streamIdentifier ++ framed ∧
    trace.map Observation.accesses = prefixTrace s ++ streamTrace s.place.code s.place.target ++ middle ++
      publishTrace s.place.code s.place.target ++ restoreTrace s.place.code s.place.localBase

theorem replay_success {s : Invocation} {prepared : Cpu} (entry : Entry s)
    (header : PrefixResult s prepared) (openedPath : LocalPath s.place.code s.cpu prepared (prefixTrace s))
    (okay : ¬refuses s.place) :
    ∃ finish trace,
      LinkedPath s.place.code s.cpu finish trace ∧ trace.length ≤ bound s ∧
      reference s (withCpu s finish) ∧ abi s (withCpu s finish) ∧ effects s (withCpu s finish) ∧
      (∀ address, ¬writes s address → finish.mem.read address = s.cpu.mem.read address) ∧
      SuccessSchedule s finish trace := by
  obtain ⟨opened, first, start⟩ := replay_success_start entry header okay
  obtain ⟨processed, middle, framed, chunks, execution, loop⟩ :=
    replay_loop entry (fun r more => replay_iteration entry r more) start.loop
  have limit : 34 + framed.length ≤ s.place.outputCapacity := loop.capacity
  have canonical : canonical (s.place.code + 463#64) = true :=
    entry.code_target (region := s.place.wrapper) (by simp [Placement.codeRegions]) (i := 463) (by change _ < 478; decide)
  have away {offset : Nat} (size : offset + 8 ≤ s.place.outputCapacity) :
      ∀ i < 478, ¬ContainsByte (s.place.target + BitVec.ofNat 64 offset) 8 (s.place.code + BitVec.ofNat 64 i) := by
    intro i hi hit
    have area : (slice s.place.output offset 8).contains _ := hit
    have fits : offset + 8 ≤ s.place.output.width := by change _ ≤ max s.place.outputCapacity 8; omega
    exact entry.separatedTarget s.place.wrapper (by simp [Placement.borrowed, Placement.codeRegions]) _
      (slice_contains fits area) ⟨i, hi, rfl⟩
  obtain ⟨shown, publish, published⟩ := replay_publish loop.wrapper loop.pc loop.live canonical
    (by rw [loop.output]; exact away (offset := 8) (by omega))
    (by rw [loop.output]; exact away (offset := 16) (by omega))
  have saved : SavedAt s shown :=
    ExitStorage entry (loop.saved entry (start.saved entry header)) published loop.output (by omega)
  have sp : shown.regs.rsp = s.place.localBase := by rw [published.regs]; exact loop.stack
  obtain ⟨finish, epilogue, done⟩ := replay_finish entry sp published.pc published.live published.image saved
  obtain ⟨trace0, linked0, accesses0⟩ := openedPath.linked
  obtain ⟨trace1, linked1, accesses1⟩ := first.linked
  obtain ⟨trace2, linked2, accesses2⟩ := publish.linked
  obtain ⟨trace3, linked3, accesses3⟩ := epilogue.linked
  let trace := trace0 ++ trace1 ++ middle ++ trace2 ++ trace3
  have linked : LinkedPath s.place.code s.cpu finish trace :=
    (((linked0.append linked1).append execution).append linked2).append linked3
  obtain ⟨registers, machine⟩ := returned_abi linked done
  have outputLen : (streamIdentifier ++ framed).length = 10 + framed.length := by rw [List.length_append]; rfl
  have enough : 24 + (streamIdentifier ++ framed).length ≤ s.place.outputCapacity := by omega
  have packedLength : publishedLength processed = BitVec.ofNat 64 (streamIdentifier ++ framed).length := by
    rw [publishedLength, loop.pointer, targetAt, loop.output, outputLen, BitVec.ofNat_add, BitVec.ofNat_add]
    bv_omega
  have headerWords := publication_words published loop.output
  have bytes : spanBytes finish.mem (targetAt s 24) (streamIdentifier ++ framed).length = streamIdentifier ++ framed := by
    rw [done.memory, publication_preserves_stream entry published loop.output enough]
    exact stream_after_loop entry header start loop
  have payloadLength : bodySize (withCpu s finish) = (streamIdentifier ++ framed).length := by
    unfold bodySize withCpu
    rw [done.memory, headerWords.2, packedLength, BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
    have physical := entry.mapped s.place.output (by simp)
    change s.place.target.toNat + max s.place.outputCapacity 8 ≤ 2 ^ 47 at physical
    omega
  have payloadBytes : bodyBytes (withCpu s finish) = streamIdentifier ++ framed := by
    unfold bodyBytes
    rw [payloadLength]
    exact bytes
  have source : s.place.input.toList.toByteArray = s.place.input := by
    apply ByteArray.ext
    simp [EthLib.Base.toList_eq_data_toList]
  have pureEncoding := loop.result.frame_encoding
  simp only [List.drop_zero, source] at pureEncoding
  have functional : reference s (withCpu s finish) := by
    refine ⟨?_, Or.inr ⟨okay, ?_, ?_, ?_, ?_⟩⟩
    · change finish.mem.readSize .q s.place.target = _
      rw [done.memory]
      exact output_header_preserved entry start loop published
    · change finish.regs.rax = 0#64
      rw [done.status, published.regs]
      rfl
    · change finish.mem.readSize .q (s.place.target + 8#64) = 24#64
      rw [done.memory, headerWords.1]
    · rw [payloadLength]
      exact enough
    · rw [payloadBytes]
      exact pureEncoding
  have countBound : trace.length ≤ bound s := by
    have overhead := prefix_cost s
    have chunked := loop.cost
    rw [show remaining s 0 = s.place.input.size from Nat.sub_zero _] at chunked
    have limits : trace.length ≤ 32 + 6 + (maxPerChunk * s.place.input.size + 2) + 7 + 8 := by
      have count0 := congrArg List.length accesses0
      rw [List.length_map] at count0
      have count1 := congrArg List.length accesses1
      rw [List.length_map] at count1
      have count2 := congrArg List.length accesses2
      rw [List.length_map] at count2
      have count3 := congrArg List.length accesses3
      rw [List.length_map] at count3
      simp only [trace, List.length_append, count0, count1, count2, count3]
      change (prefixTrace s).length + 6 + middle.length + 7 + 8 ≤ _
      omega
    change trace.length ≤ 64 + maxPerChunk * s.place.input.size
    omega
  refine ⟨finish, trace, linked, countBound, functional, registers, machine,
    (fun address outside => (congrArg (fun m => m.read address) done.memory).trans
      (retained_from_start start loop published address outside)), ?_⟩
  refine ⟨⟨framed, middle.map Observation.accesses, loop.schedule, payloadLength, payloadBytes, ?_⟩⟩
  simp only [trace, List.map_append, accesses0, accesses1, accesses2, accesses3, loop.output]

end Snappy.FrameCompress.X86_64

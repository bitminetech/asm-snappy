import SnappyProofs.FrameCompress.X86_64IterationMemory

namespace Snappy.FrameCompress.X86_64
open X86
open Snappy.ReadLength.X86_64 (Access)
open Snappy.CompressBlock.X86_64 (ContainsByte Extent spanBytes)
open Snappy.FrameCompress (selectedChunk BlockEncoding)

private theorem compressed_encoding {s : Invocation} {prep ready finish : Cpu} {position count : Nat}
    {data : ByteArray} {events : List Observation} (step : EncodePhase s prep ready finish position count data events) :
    BlockEncoding (chunkBytes s position count).toList (encodedBody count data) := by
  have shape := Snappy.FrameCompress.block_with_preamble (by
    rw [chunk_size step.layout.inputBound]
    exact step.layout.chunkBound) step.compressed.encoding
  rw [chunk_size step.layout.inputBound] at shape
  exact shape

theorem replay_iteration {s : Invocation} {cpu : Cpu} {position cursor : Nat}
    (entry : Entry s) (state : LoopReady s cpu position cursor) (more : position < s.place.input.size) :
    ∃ finish block events, LinkedPath s.place.code cpu finish events ∧
      IterationDone s cpu finish position cursor block events := by
  obtain ⟨start, readyC, afterC, headC, pathC, prep, readyB, afterB, data, pathB, select, packet,
    first, input, stable, count, target, _, invokeC, callC, crc, preamblePath, preamble, invokeB, callB, encoder,
    emitReady, emitted, chosen, effect⟩ := replay_iteration_core entry state more
  let width := nextWidth s position
  let source := (chunkBytes s position width).toList
  let block := encodedBody width data
  let kind := chooseKind source.length block.length
  let payload := choosePayload kind source block
  have countSource : source.length = width := by
    rw [input_list_size, chunk_size input.inputBound]
  have encoded := compressed_encoding encoder
  have reference : packetBytes kind source payload = itemBytes s position block := chosen_reference source block
  have budget : (itemBytes s position block).length ≤ 8 + width := by
    rw [← reference, packetBytes_length]
    exact Nat.add_le_add_left (Nat.le_trans (choosePayload_fits source block) (Nat.le_of_eq countSource)) 8
  have capacity := state.chunkCapacity more
  have outputFit : cursor + (itemBytes s position block).length ≤ s.place.outputCapacity := by omega
  have selectionStart : select.regs.rbp = targetAt s cursor :=
    (chosen.replay.kept .rbp (by decide) (by decide) (by decide) (by decide)).trans emitReady.output
  have effectMem := effect.span
  rw [reference, selectionStart] at effectMem
  have cursorNext : packet.regs.rbp = targetAt s (cursor + (itemBytes s position block).length) := by
    have h := congrArg List.length reference
    rw [packetBytes_length] at h
    rw [effect.cursor, selectionStart, h, target_add]
  have previous : CellsOutside cpu.mem afterB.mem (workRegion s) := by
    rw [← stable]
    exact ((crc.smallFrame input).trans preamble.smallFrame).trans
      (encoder.smallFrame preamble.ready.sp)
  have past : CellsOutside cpu.mem packet.mem
      (fun a => workRegion s a ∨ ContainsByte (targetAt s cursor) (itemBytes s position block).length a) := by
    intro a apart
    exact (effectMem.outside a (fun hit => apart (.inr hit))).trans
      ((congrArg (fun m => m.read a) chosen.replay.memory).trans (previous a (fun hit => apart (.inl hit))))
  have preserved (r : GPR) (a : r ≠ .rax) (b : r ≠ .rbp) (c : r ≠ .rcx) (d : r ≠ .rsi) (e : r ≠ .rdx) :
      packet.regs.get r = afterB.regs.get r :=
    (effect.kept r a b c d).trans (chosen.replay.kept r a c e d)
  have stack : packet.regs.rsp = s.place.localBase :=
    (preserved .rsp (by decide) (by decide) (by decide) (by decide) (by decide)).trans encoder.compressed.stack
  have src : packet.regs.rbx = s.place.source := by
    refine (preserved .rbx (by decide) (by decide) (by decide) (by decide) (by decide)).trans ?_
    exact (preserve_encoder_call encoder .rbx encoder.compressed.restores.rbx (by decide) (by decide) (by decide)
      (by decide)).trans ((preamble.kept .rbx (by decide) (by decide) (by decide)).trans
      ((crc.kept .rbx (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans input.source))
  have positionWord : packet.regs.r15 = BitVec.ofNat 64 position := by
    refine (preserved .r15 (by decide) (by decide) (by decide) (by decide) (by decide)).trans ?_
    exact (preserve_encoder_call encoder .r15 encoder.compressed.restores.r15 (by decide) (by decide) (by decide)
      (by decide)).trans ((preamble.kept .r15 (by decide) (by decide) (by decide)).trans
      ((crc.kept .r15 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans input.position))
  have work : packet.regs.r13 = s.place.scratch :=
    (preserved .r13 (by decide) (by decide) (by decide) (by decide) (by decide)).trans
      ((preserve_encoder_call encoder .r13 encoder.compressed.restores.r13 (by decide) (by decide)
        (by decide) (by decide)).trans preamble.ready.scratch)
  have sizeWord : packet.regs.r12.toNat = s.place.input.size := by
    have a := preserved .r12 (by decide) (by decide) (by decide) (by decide) (by decide)
    have b := preserve_encoder_call encoder .r12 encoder.compressed.restores.r12 (by decide)
      (by decide) (by decide) (by decide)
    have c := preamble.kept .r12 (by decide) (by decide) (by decide)
    have d := crc.kept .r12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    exact (congrArg BitVec.toNat (a.trans (b.trans (c.trans (d.trans count))))).trans state.count
  have output : packet.regs.r14 = s.place.target := by
    have a := preserved .r14 (by decide) (by decide) (by decide) (by decide) (by decide)
    have b := preserve_encoder_call encoder .r14 encoder.compressed.restores.r14 (by decide)
      (by decide) (by decide) (by decide)
    have c := preamble.kept .r14 (by decide) (by decide) (by decide)
    have d := crc.kept .r14 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    exact a.trans (b.trans (c.trans (d.trans (target.trans state.output))))
  let permit := fun a => workRegion s a ∨ ContainsByte (targetAt s cursor) (itemBytes s position block).length a
  have validBorrow (r : Extent) (h : r ∈ s.place.borrowed) (a : Val) (inside : r.contains a) : ¬permit a := by
    have away := IterationDone.borrowed entry r h outputFit a inside
    exact fun hit => hit.elim away.1 away.2
  have safeWord : packet.mem.readSize .q (packet.regs.rsp + 8#64) = BitVec.ofNat 64 width := by
    have saved : afterB.mem.readSize .q (s.place.localBase + 8#64) =
        prep.mem.readSize .q (s.place.localBase + 8#64) := by
      apply Mem.readN_congr
      exact encoder.keeps_slot entry preamble.ready.sp 8 (.inl rfl)
    have afterSelect : select.mem.readSize .q (s.place.localBase + 8#64) =
        prep.mem.readSize .q (s.place.localBase + 8#64) := by
      rw [chosen.replay.memory, saved]
    rw [stack]
    apply BitVec.eq_of_toNat_eq
    have good : packet.mem.readSize .q (s.place.localBase + 8#64) = select.mem.readSize .q (s.place.localBase + 8#64) := by
      apply Mem.readN_congr
      intro i hi
      change i < 8 at hi
      apply effectMem.outside
      intro inOutput
      have inSpan : (slice s.place.output cursor (itemBytes s position block).length).contains _ := inOutput
      have fit : cursor + (itemBytes s position block).length ≤ s.place.output.width := by
        change _ ≤ max s.place.outputCapacity 8
        omega
      exact entry.separatedStack s.place.output (by simp) _
        (checksum_slot_inside (word := s.place.localBase + 8#64) (by simp [checksumSlots]) ⟨i, hi, rfl⟩)
        (slice_contains fit inSpan)
    rw [good, afterSelect, preamble.ready.sizeWord, BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
    have w := input.chunkBound
    omega
  have jumpTarget : canonical (s.place.code + 422#64) = true :=
    entry.code_target (region := s.place.wrapper) (by simp [Placement.codeRegions]) (i := 422) (by change _ < 478; decide)
  obtain ⟨joined, joinEvents, joinPath, joinLen, joinPC, joinRegs, joinMem, joinLive, joinSeen⟩ :
      ∃ joined trace, LinkedPath s.place.code packet joined trace ∧ trace.length ≤ 1 ∧
        joined.rip = s.place.code + 422#64 ∧ joined.regs = packet.regs ∧ joined.mem = packet.mem ∧ joined.ms = none ∧
        trace.map Observation.accesses = chosenJoinTrace s.place kind := by
    cases k : kind
    · have atJoin : packet.rip = s.place.code + 342#64 := by
        have h := effect.pc
        change packet.rip = atOffset s.place.code kind.copyDone at h
        rw [k] at h
        exact h
      have path := replay_copy_join effect.loaded atJoin effect.live jumpTarget
      obtain ⟨tr, linked, observed⟩ := path.linked
      have steps := congrArg List.length observed
      simp at steps
      exact ⟨_, tr, linked, by omega, rfl, rfl, rfl, effect.live, observed⟩
    · have atJoin : packet.rip = s.place.code + 422#64 := by
        have h := effect.pc
        change packet.rip = atOffset s.place.code kind.copyDone at h
        rw [k] at h
        exact h
      exact ⟨packet, [], .done _, by change 0 ≤ 1; decide, atJoin, rfl, rfl, effect.live, rfl⟩
  have loopTarget : canonical (s.place.code + 116#64) = true :=
    entry.code_target (region := s.place.wrapper) (by simp [Placement.codeRegions]) (i := 116) (by change _ < 478; decide)
  obtain ⟨finish, advance, pc, live, memory, registers⟩ :=
    replay_advance (joinMem.symm ▸ effect.loaded) joinPC joinLive loopTarget
  have sameMem : finish.mem = packet.mem := memory.trans joinMem
  have eqReg : finish.regs = packet.regs.set .r15 (BitVec.ofNat 64 (position + width)) := by
    rw [registers, joinRegs, joinMem, safeWord, positionWord, BitVec.ofNat_add_ofNat]
  have sourceFit := input.inputBound
  have next : LoopReady s finish (position + width) (cursor + (itemBytes s position block).length) := by
    have post : CellsOutside cpu.mem finish.mem permit := sameMem.symm ▸ past
    refine ⟨pc, live, ?_, ?_, ?_, ?_, ?_, ?_, ?_, sameMem.symm ▸ effect.loaded, ?_, ?_, ?_,
      state.scratchRoom, sourceFit, ?_⟩
    · rw [eqReg, Regs.set]; exact stack
    · rw [eqReg, Regs.set]; exact src
    · rw [eqReg, Regs.set]; exact sizeWord
    · rw [eqReg, Regs.set, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := entry.source_length; omega)]
    · rw [eqReg, Regs.set]; exact output
    · rw [eqReg, Regs.set]; exact cursorNext
    · rw [eqReg, Regs.set]; exact work
    · exact post.checksum state.crc
        (validBorrow s.place.checksum (by simp [Placement.borrowed, Placement.codeRegions]))
        (validBorrow s.place.table (by simp [Placement.borrowed]))
    · exact post.encoder state.encoder
        (validBorrow s.place.encoder (by simp [Placement.borrowed, Placement.codeRegions]))
    · exact post.payload state.sourceBytes (validBorrow s.place.payload (by simp [Placement.borrowed]))
    · have formula (n : Nat) : 10 ≤ SnappyReference.frameBound n := by
        unfold SnappyReference.frameBound
        change 10 ≤ 10 + n + _
        omega
      have sumFits := formula (remaining s (position + width))
      change cursor + (itemBytes s position block).length + SnappyReference.frameBound (remaining s (position + width)) - 10 ≤ _
      change cursor + (8 + width) + (SnappyReference.frameBound (remaining s (position + width)) - 10) ≤ _ at capacity
      omega
  obtain ⟨t0, p0, a0⟩ := first.linked
  obtain ⟨tc, pc', ac⟩ := invokeC.linked
  obtain ⟨tp, pp, ap⟩ := preamblePath.linked
  obtain ⟨tb, pb, ab⟩ := invokeB.linked
  obtain ⟨te, pe, ae⟩ := emitted.linked
  obtain ⟨ta, pa, aa⟩ := advance.linked
  let trace := t0 ++ tc ++ pathC ++ tp ++ tb ++ pathB ++ te ++ joinEvents ++ ta
  have retires : LinkedPath s.place.code cpu finish trace :=
    (((((((p0.append pc').append callC).append pp).append pb).append callB).append pe).append joinPath).append pa
  have limited : trace.length ≤ maxPerChunk := by
    have rawCost := Nat.le_trans encoder.compressed.cost (encoder_bound_monotone input.chunkBound)
    have crcCost := crc.leafTraceLength
    have limit := input.chunkBound
    have prepCost : (varintTrace s.place.code (preambleAt s.place) width 3).length ≤ 24 := varintTrace_bound
    have emitCost := emitTrace_bound (s := s) (cpu := afterB) (selected := select) (kind := kind) (n := payload.length)
    have useful : payload.length ≤ width := by
      have h := choosePayload_fits source block
      exact Nat.le_trans h (Nat.le_of_eq countSource)
    have n0 := congrArg List.length a0
    rw [List.length_map] at n0
    have nc := congrArg List.length ac
    rw [List.length_map] at nc
    have np := congrArg List.length ap
    rw [List.length_map] at np
    have nb := congrArg List.length ab
    rw [List.length_map] at nb
    have ne := congrArg List.length ae
    rw [List.length_map] at ne
    have na := congrArg List.length aa
    rw [List.length_map] at na
    simp only [trace, List.length_append, n0, nc, np, nb, ne, na, crc.argumentTrace, crcCost]
    change 7 + 6 + (10 * width + 13) + (2 + (varintTrace s.place.code (preambleAt s.place) width 3).length) +
      5 + pathB.length + (emitTrace s.place.code afterB select kind payload.length).length + joinEvents.length + 2 ≤ maxPerChunk
    unfold maxPerChunk
    omega
  refine ⟨finish, block, trace, retires, ⟨next, encoded, limited, ?_, ?_, ?_⟩⟩
  · intro i hi
    rw [sameMem]
    have written := Snappy.CompressBlock.X86_64.spanBytes_at
      (m := packet.mem) (source := targetAt s cursor) (length := (itemBytes s position block).length)
      (i := i) (by simpa [spanBytes] using hi)
    have data := congrArg (fun bs : List UInt8 => bs[i]?) effectMem.contents
    rw [List.getElem?_eq_getElem (by simpa [spanBytes] using hi), List.getElem?_eq_getElem hi,
      Option.some.injEq] at data
    have result := congrArg UInt8.toBitVec (written.symm.trans data)
    exact result
  · intro a b c
    rw [sameMem]
    exact past a (by rintro (h | h); exact b h; exact c h)
  · obtain ⟨raw, rawRun, grouped⟩ := encoder.compressed.groups_eq callB
    have sourceView := (encoder.args.layout entry preamble.ready).2
    have packetFits : cursor + 8 + payload.length ≤ s.place.outputCapacity := by
      have shape := congrArg List.length reference
      rw [packetBytes_length] at shape
      omega
    refine ⟨crc.entry, packetFits, ⟨readyB, afterB, data, raw, encoder.layout, grouped ▸ rawRun,
      grouped ▸ encoder.compressed, sourceView, rfl, ?_⟩⟩
    change te.map Observation.accesses = emitTrace s.place.code afterB select kind payload.length at ae
    have stackSel : select.regs.rsp = s.place.localBase :=
      (chosen.replay.kept .rsp (by decide) (by decide) (by decide) (by decide)).trans encoder.compressed.stack
    have address : payloadSource select kind = chosenAddress s.place position kind := by
      cases kind with
      | compressed => exact chosen.replay.scratch.trans emitReady.compressStart
      | uncompressed =>
        change select.regs.get .rbx + select.regs.get .r15 = _
        rw [chosen.replay.kept .rbx (by decide) (by decide) (by decide) (by decide),
          chosen.replay.kept .r15 (by decide) (by decide) (by decide) (by decide)]
        exact emitReady.rawStart
    have header : packetHeaderTrace s.place.code select kind = chosenHeaderTrace s.place cursor kind := by
      cases kind <;> simp only [packetHeaderTrace, chosenHeaderTrace, stackSel, selectionStart, targetAt]
    have advanceStack : joined.regs.rsp = s.place.localBase := by rw [joinRegs, stack]
    change trace.map Observation.accesses = roundPrefixTrace s position width ++
      (rawGroups raw []).map Observation.accesses ++ roundSuffixTrace s position cursor kind payload.length
    simp only [trace, List.map_append, a0, ac, ap, ab, ae, aa, crc.argumentTrace, crc.schedule,
      joinSeen, roundPrefixTrace, roundSuffixTrace, emitTrace, encoder.compressed.stack,
      header, address, selectionStart, targetAt, advanceStack, List.append_assoc]
    rw [grouped]

end Snappy.FrameCompress.X86_64

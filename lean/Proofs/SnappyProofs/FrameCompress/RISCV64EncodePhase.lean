import SnappyProofs.FrameCompress.RISCV64CRCCall
import SnappyProofs.FrameCompress.RISCV64CRCArgs
import SnappyProofs.FrameCompress.RISCV64RawArgs
import SnappyProofs.FrameCompress.RISCV64RawRetain
import SnappyProofs.FrameCompress.RISCV64VarintRead
import SnappyProofs.FrameCompress.RISCV64GateMemory
import SnappyProofs.CompressBlock.RISCV64Verified

noncomputable section

set_option maxRecDepth 30000
set_option maxHeartbeats 10000000

namespace Snappy.FrameCompress.RISCV64
open LeanRV64D SnappyProofs.RISCV64Scalar SnappyProofs.ARM64Memory
open Snappy.Compress.RISCV64
open Snappy.ReadLength.RISCV64 (Event Region site separatedPoint)
open Snappy.GetUncompressedLength.RISCV64 (containsSubregion)
open Snappy.FrameCompress (preamble preamble_size)

private theorem copyLoopRegisters {p : Placement} {before after : CPU} {position cursor : Nat}
    (state : LoopRegisters p before position cursor)
    (sp : after.reg 2 = before.reg 2) (source : after.reg 9 = before.reg 9)
    (count : after.reg 18 = before.reg 18) (scratch : after.reg 19 = before.reg 19)
    (target : after.reg 20 = before.reg 20) (pos : after.reg 21 = before.reg 21)
    (dst : after.reg 22 = before.reg 22) (tmp : after.reg 24 = before.reg 24) :
    LoopRegisters p after position cursor :=
  ⟨⟨sp.trans state.general.stack,source.trans state.general.payload,count.trans state.general.count,
     scratch.trans state.general.scratch,target.trans state.general.output⟩,
   pos.trans state.position,dst.trans state.cursor,tmp.trans state.compressed⟩

theorem preamble_preserves_stack {s : Invocation} (entry : Entry rawImage s) (memory : Memory)
    (space : ProducesOutput s.place) {width offset : Nat} (widthBound : width ≤ 65536) (fits : offset + 8 ≤ 112) :
    (writeVarint memory (preambleAt s.place) (preamble width)).read64 (s.place.stackAt offset) =
      memory.read64 (s.place.stackAt offset) := by
  apply read64_eq_of_cells
  intro j lane
  apply varintWrite_frame
  intro i byte same
  have bank : s.place.fullStack.contains (s.place.stackAt offset + BitVec.ofNat 64 j) 1 := by
    rw [stackAt_add]
    exact stackWithin entry (by omega) (by decide)
  have scratchByte : (scratchData s.place).contains (preambleAt s.place + BitVec.ofNat 64 i) 1 := by
    have tiny := preamble_size width widthBound
    have safe : 32768 + i + 1 ≤ 109264 := by omega
    have inside := Snappy.ReadLength.RISCV64.containsOffset (scratch_native entry space) safe (by decide : 0 < 1)
    have address : preambleAt s.place + BitVec.ofNat 64 i = (scratchData s.place).base + BitVec.ofNat 64 (32768 + i) := by
      change s.place.scratch.base + 32776#64 + BitVec.ofNat 64 i =
        s.place.scratch.base + 8#64 + BitVec.ofNat 64 (32768 + i)
      have offset : 8#64 + BitVec.ofNat 64 32768 = 32776#64 := by decide +kernel
      rw [BitVec.ofNat_add, BitVec.add_assoc (s.place.scratch.base) (8#64),
        ← BitVec.add_assoc (8#64), offset, ← BitVec.add_assoc]
    exact address.symm ▸ inside
  have outer := Snappy.ReadLength.RISCV64.containsOffset (entry.valid s.place.scratch (by simp))
    (offset := 8) (width := 109264) (by have cap := entry.scratchGeometric.2; have enough := space.1; omega) (by decide)
  exact separatedPoint (scratchStackSeparate entry) (containsSubregion outer scratchByte) (same ▸ bank)

private theorem scratchOutputApart {s : Invocation} (entry : Entry rawImage s) :
    s.place.scratch.disjoint s.place.output := by
  have all := entry.separate
  change [s.place.wrapperPC, s.place.crcPC, s.place.rawPC rawImage, s.place.input, s.place.output,
    s.place.scratch, s.place.fullStack, s.place.crcTable].Pairwise Region.disjoint at all
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false] at all
  exact disjoint_symm (all.2.2.2.2.1 s.place.scratch (Or.inl rfl))

private theorem stack_write_preserves_output {s : Invocation} (entry : Entry rawImage s)
    (memory : Memory) {addr : Addr} (output : s.place.output.contains addr 1)
    {off : Nat} (fits : off + 8 ≤ 112) (word : Addr) :
    (memory.write64 (s.place.stackAt off) word).cells addr = memory.cells addr := by
  apply write64_cells_outside
  intro i small same
  have stk : s.place.fullStack.contains (s.place.stackAt off + BitVec.ofNat 64 i) 1 := by
    rw [stackAt_add]
    exact stackWithin entry (by omega) (by decide)
  exact separatedPoint (outputStackSeparate entry) output (same.symm ▸ stk)

def encodePrefixTrace (p : Placement) (position : Nat) : List Event :=
  site p.code 128 4 :: widthTrace p position ++ crcCallTrace p

structure EncodedIteration (s : Invocation) (before after : Cursor s) (position cursor width : Nat)
    (raw : ByteArray) (crcEvents trace : List Event) : Prop where
  pc : after.cpu.pc = s.place.code + 208#64
  layout : LoopRegisters s.place after.cpu position cursor
  widthReg : after.cpu.reg 23 = BitVec.ofNat 64 width
  sum : after.memory.read64 (s.place.stackAt 96) =
    Snappy.Crc32c.RISCV64.maskedOutput (chunkBytes s.place position width)
  header : ∀ i b, (preamble width)[i]? = some b →
    after.memory.read8 (preambleAt s.place + BitVec.ofNat 64 i) = b.toBitVec
  output : ∀ addr, s.place.output.contains addr 1 → after.memory.cells addr = before.memory.cells addr
  saved : FrameSaved s before.memory → FrameSaved s after.memory
  fits : position + width ≤ s.place.bytes.length
  widthRange : 0 < width ∧ width ≤ 65536
  crc : ∃ atCall : Cursor s, CRCReady s atCall position width ∧ crcEvents = crcTrace atCall position width
  fixed : FixedRegs before.cpu after.cpu
  crcCost : crcEvents.length = 11 * width + 22
  encoderCost : trace.length ≤ Encoder.retirementBound width
  invoked : ∃ atCall : Cursor s, RawReady s atCall position width ∧
    EncoderReturned s rawImage (rawCall atCall position width) after raw trace

theorem encode_iteration {s : Invocation} (entry : Entry rawImage s) (cur : Cursor s) {position cursor : Nat}
    (pc : cur.cpu.pc = s.place.code + 128#64) (layout : LoopRegisters s.place cur.cpu position cursor)
    (remaining : position < s.place.bytes.length) (space : ProducesOutput s.place) :
    ∃ after : Cursor s, ∃ encoded : ByteArray, ∃ crcEvents rawEvents : List Event,
      Path s.place.code (encodePrefixTrace s.place position ++ crcEvents ++
        linearTrace s.place.code 160 varintSetup ++ scheduleVarint s.place 3 (nextWidth s.place position) (preambleAt s.place) ++
        rawArgsTrace s.place ++ rawEvents) cur.machine after.machine ∧
      EncodedIteration s cur after position cursor (nextWidth s.place position) encoded crcEvents rawEvents := by
  let width := nextWidth s.place position
  have fitWidth : position + width ≤ s.place.bytes.length := by unfold width nextWidth; omega
  have widthRange : 0 < width ∧ width ≤ 65536 := by unfold width nextWidth; omega
  obtain ⟨guard, tested, proceed, gprView, guardMem⟩ := loop_test entry cur pc layout (by omega)
  have pc132 : guard.cpu.pc = s.place.code + 132#64 := by
    simpa only [ite_eq_right (Nat.not_le_of_lt remaining)] using proceed
  have q (r : Reg) : guard.cpu.reg r = cur.cpu.reg r := by simp only [CPU.reg, gprView]
  have state := copyLoopRegisters layout (q 2) (q 9) (q 18) (q 19) (q 20) (q 21) (q 22) (q 24)
  obtain ⟨sized, sizing, pc144, widthReg, sizedKeeps, sizedMem⟩ := chunk_width entry guard pc132 state remaining
  have sg (r : Reg) (a : r ≠ 5#5 := by decide) (b : r ≠ 23#5 := by decide) := sizedKeeps r a b
  have sizedState := copyLoopRegisters state (sg 2) (sg 9) (sg 18) (sg 19) (sg 20) (sg 21) (sg 22) (sg 24)
  obtain ⟨atCRC, prepares, crcReady, callState, countSetup, crcArgsFixed, argsMem⟩ := prepare_crc entry sized pc144 sizedState widthReg fitWidth
  obtain ⟨checksum, checked, crcDone⟩ := invoke_crc entry crcReady
  have cg (r : Reg) (a : r ≠ 5 := by decide) (b : r ≠ 6 := by decide) (c : r ≠ 10 := by decide)
      (d : r ≠ 12 := by decide) (e : r ≠ 13 := by decide) (f : r ≠ 14 := by decide)
      (g : r ≠ 15 := by decide) (h : r ≠ 16 := by decide) := crcDone.kept r a b c d e f g h
  have crcState := copyLoopRegisters callState (cg 2) (cg 9) (cg 18) (cg 19) (cg 20) (cg 21) (cg 22) (cg 24)
  have crcCount := (cg 23).trans (countSetup.trans widthReg)
  obtain ⟨preambleReady, preambled, preambleDone⟩ :=
    write_preamble entry checksum crcDone.pc crcState crcCount widthRange.2 space
  have pg (r : Reg) (a : r ≠ 5#5 := by decide) (b : r ≠ 6#5 := by decide) (c : r ≠ 10#5 := by decide) :=
    preambleDone.kept r a b c
  have preambleState := copyLoopRegisters crcState (pg 2) (pg 9) (pg 18) (pg 19) (pg 20) (pg 21) (pg 22) (pg 24)
  have preambleStack (offset : Nat) (limit : offset + 8 ≤ 112) :
      preambleReady.memory.read64 (s.place.stackAt offset) = checksum.memory.read64 (s.place.stackAt offset) := by
    rw [preambleDone.bytes]
    exact preamble_preserves_stack entry _ space widthRange.2 limit
  have ptr : preambleReady.memory.read64 (s.place.stackAt 80) = chunkAddress s.place position := by
    rw [preambleStack 80 (by decide), crcDone.memory]
    unfold Placement.stackAt
    rw [write64_read64_slot _ _ _ 80 96 (by decide) (by decide) (by decide) (by decide),
      ite_eq_right (by decide : (80 : Nat) ≠ 96)]
    exact crcReady.source
  have count : (preambleReady.memory.read64 (s.place.stackAt 88)).toNat = width := by
    rw [preambleStack 88 (by decide), crcDone.memory]
    unfold Placement.stackAt
    rw [write64_read64_slot _ _ _ 88 96 (by decide) (by decide) (by decide) (by decide),
      ite_eq_right (by decide : (88 : Nat) ≠ 96)]
    exact crcReady.count
  obtain ⟨raw, prepareRaw, rawReady, rawState, rawMem, stays⟩ :=
    prepare_raw entry preambleReady preambleDone.pc preambleState ptr count preambleDone.cursor widthRange fitWidth space
  obtain ⟨after, encoded, rawEvents, rawPath, returned, encoderCost⟩ :=
    invoke_raw entry Snappy.CompressBlock.RISCV64.verified rawReady
  have eg (r : Reg) (p : Encoder.Preserved r := by unfold Encoder.Preserved; decide) :
      after.cpu.reg r = raw.cpu.reg r := returned.registers r p
  have next := copyLoopRegisters rawState (eg 2) (eg 9) (eg 18) (eg 19) (eg 20) (eg 21) (eg 22) (eg 24)
  have finalCount : after.cpu.reg 23 = BitVec.ofNat 64 width :=
    (eg 23).trans ((stays 23 (by decide) (by decide) (by decide) (by decide)).trans ((pg 23).trans crcCount))
  have sum : after.memory.read64 (s.place.stackAt 96) =
      Snappy.Crc32c.RISCV64.maskedOutput (chunkBytes s.place position width) := by
    rw [raw_preserves_stack entry rawReady returned (offset := 96) (by decide), rawMem]
    unfold Placement.stackAt
    rw [write64_read64_slot _ _ _ 96 104 (by decide) (by decide) (by decide) (by decide),
      ite_eq_right (by decide : (96 : Nat) ≠ 104)]
    change preambleReady.memory.read64 (s.place.stackAt 96) = _
    rw [preambleStack 96 (by decide)]
    exact crcDone.word
  have header (i : Nat) (b : UInt8) (found : (preamble width)[i]? = some b) :
      after.memory.read8 (preambleAt s.place + BitVec.ofNat 64 i) = b.toBitVec := by
    let addr := preambleAt s.place + BitVec.ofNat 64 i
    have inside := (List.getElem?_eq_some_iff.mp found).1
    have cells := raw_preserves_preamble entry rawReady returned inside
    have unchanged : raw.memory.cells addr = preambleReady.memory.cells addr := by
      rw [rawMem]
      apply write64_cells_outside
      intro j tiny same
      have stack : s.place.fullStack.contains (s.place.stackAt 104 + BitVec.ofNat 64 j) 1 := by
        rw [stackAt_add]
        exact stackWithin entry (by omega) (by decide)
      have natAddr := scratchData_address entry space (by have len := preamble_size width widthRange.2; omega : i < 65536)
      have region := rawGeometry entry rawReady
      have mapped : (scratchData s.place).contains addr 1 := by
        change _ ≤ addr.toNat ∧ addr.toNat + 1 ≤ (scratchData s.place).base.toNat + 109264
        change addr.toNat = _ at natAddr
        rw [natAddr]
        have len := preamble_size width widthRange.2
        omega
      exact separatedPoint (scratchStackSeparate entry) (containsSubregion region.scratch mapped) (same ▸ stack)
    have bytes := writeVarintRead (preamble width) checksum.memory (preambleAt s.place) i b found
      (by have len := preamble_size width widthRange.2; omega)
    rw [← preambleDone.bytes] at bytes
    unfold Arm64.Memory.read8 at bytes ⊢
    rw [cells, unchanged]
    exact bytes
  have saved : FrameSaved s cur.memory → FrameSaved s after.memory := by
    intro previous i small
    rw [raw_preserves_stack entry rawReady returned (by omega : 8 * i + 8 ≤ 104), rawMem]
    have original : FrameSaved s preambleReady.memory := by
      intro j bound
      rw [preambleStack (8 * j) (by omega), crcDone.memory, argsMem, sizedMem, guardMem]
      exact ((previous.writeLocal (slot := 10) (by decide) (by decide) _).writeLocal (slot := 11)
        (by decide) (by decide) _).writeLocal (slot := 12) (by decide) (by decide) _ j bound
    exact original.writeLocal (slot := 13) (by decide) (by decide) _ i small
  have output (addr : Addr) (mapped : s.place.output.contains addr 1) :
      after.memory.cells addr = cur.memory.cells addr := by
    have geo := rawGeometry entry rawReady
    have fromStack (hit : s.place.fullStack.contains addr 1) : False :=
      separatedPoint (outputStackSeparate entry) mapped hit
    have fromScratch (hit : s.place.scratch.contains addr 1) : False :=
      separatedPoint (scratchOutputApart entry) hit mapped
    have outside : ¬ChangedByEncoder (rawCall raw position width) encoded addr := by
      intro changed
      rcases changed with cursorWord | workspace | lowerStack | result
      · exact fromStack (containsSubregion geo.cursor cursorWord)
      · exact fromScratch (containsSubregion geo.scratch (containsSubregion geo.table workspace))
      · exact fromStack (containsSubregion geo.stack lowerStack)
      · exact fromScratch (containsSubregion geo.scratch
          (containsSubregion geo.target (containsSubregion (actualPatchWithin returned.bound) result)))
    rw [(returned.outside addr outside).1]
    change raw.memory.cells addr = cur.memory.cells addr
    rw [rawMem, stack_write_preserves_output entry _ mapped (by decide)]
    rw [preambleDone.bytes, varintWrite_frame]
    · rw [crcDone.memory, stack_write_preserves_output entry _ mapped (by decide), argsMem,
        stack_write_preserves_output entry _ mapped (by decide), stack_write_preserves_output entry _ mapped (by decide),
        sizedMem, guardMem]
    · intro i inside same
      change i < (preamble width).length at inside
      have len := preamble_size width widthRange.2
      have natAddr := scratchData_address entry space (by omega : i < 65536)
      have lane : (scratchData s.place).contains (preambleAt s.place + BitVec.ofNat 64 i) 1 := by
        change _ ≤ (preambleAt s.place + BitVec.ofNat 64 i).toNat ∧
          (preambleAt s.place + BitVec.ofNat 64 i).toNat + 1 ≤ (scratchData s.place).base.toNat + 109264
        rw [natAddr]
        omega
      exact fromScratch (same.symm ▸ containsSubregion geo.scratch lane)
  have fixed : FixedRegs cur.cpu after.cpu := by
    intro r stay
    exact (eg r stay.preserved).trans ((stays r (stay.ne (by decide)) (stay.ne (by decide))
      (stay.ne (by decide)) (stay.ne (by decide))).trans
      ((pg r (stay.ne (by decide)) (stay.ne (by decide)) (stay.ne (by decide))).trans
      ((cg r (stay.ne (by decide)) (stay.ne (by decide)) (stay.ne (by decide)) (stay.ne (by decide))
        (stay.ne (by decide)) (stay.ne (by decide)) (stay.ne (by decide)) (stay.ne (by decide))).trans
      ((crcArgsFixed r stay).trans ((sg r (stay.ne (by decide)) (stay.ne (by decide))).trans (q r))))))
  rw [raw_input_length rawReady] at encoderCost
  refine ⟨after, encoded, crcTrace atCRC position width, rawEvents, ?_,
    ⟨returned.pc, next, finalCount, sum, header, output, saved, fitWidth, widthRange, ⟨atCRC,crcReady,rfl⟩, fixed, crcDone.steps, encoderCost, raw, rawReady, returned⟩⟩
  simpa only [encodePrefixTrace, List.append_assoc, List.cons_append] using
    Path.step tested (sizing.append (prepares.append (checked.append (preambled.append (prepareRaw.append rawPath)))))

end Snappy.FrameCompress.RISCV64

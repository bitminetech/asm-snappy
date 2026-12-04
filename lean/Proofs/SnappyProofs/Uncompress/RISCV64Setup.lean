import SnappyProofs.Uncompress.RISCV64Transfers
import SnappyProofs.Uncompress.RISCV64Frame
import SnappyProofs.GetUncompressedLength.RISCV64Call

noncomputable section

namespace Snappy.Uncompress.RISCV64

open LeanRV64D LeanRV64D.Functions SnappyProofs.RISCV64Scalar
open Snappy.Crc32c.RISCV64 (Site)
open Snappy.ReadLength.RISCV64 (Event containsOffset separatedPoint)
open Snappy.GetUncompressedLength.RISCV64 (byteOffsetNat retireLinkedCall stackAddress retireMove retireAdd retireStackArgument stackArgImmediate wrapperData)

def reviewed (offset : Nat) : Site := (siteAt offset).getD reserveSite

def payloadOffsetWord (start : Invocation) : Addr := start.memory.read64 (start.place.header.base + 8#64)
def countWord (start : Invocation) : Addr := start.memory.read64 (start.place.header.base + 16#64)

def saveOutputCPU (start : Invocation) : CPU :=
  ((frameCPU start 9).put 9 start.place.output).advance 2

def loadOffsetCPU (start : Invocation) : CPU :=
  ((saveOutputCPU start).put 5 (payloadOffsetWord start)).advance 4

def payloadCPU (start : Invocation) : CPU :=
  ((loadOffsetCPU start).put 5 start.place.input.base).advance 2

def countCPU (start : Invocation) : CPU :=
  (((payloadCPU start).advance 2).put 5 (countWord start)).advance 4

def spanCPU (start : Invocation) : CPU :=
  (((countCPU start).advance 2).put 10 (start.place.stackAt 80)).advance 2

def resultCPU (start : Invocation) : CPU := ((spanCPU start).put 11 (start.place.stackAt 96)).advance 2

def localSpanMemory (start : Invocation) : Memory :=
  (frameMemory start 9).write64 (start.place.stackAt 80) start.place.input.base

def beforeReaderMemory (start : Invocation) : Memory :=
  (localSpanMemory start).write64 (start.place.stackAt 88) (countWord start)

def beforeReaderCPU (start : Invocation) : CPU :=
  { (resultCPU start).put 1 (start.place.code + 44#64) with pc := readerBase start.place.code }

def setupTrace (p : Placement) : List Event :=
  [Snappy.ReadLength.RISCV64.site p.code 20 2,
   Snappy.ReadLength.RISCV64.site p.code 22 4 [⟨.read, p.header.base + 8#64, 8⟩],
   Snappy.ReadLength.RISCV64.site p.code 26 2,
   Snappy.ReadLength.RISCV64.site p.code 28 2 [⟨.write, p.stackAt 80, 8⟩],
   Snappy.ReadLength.RISCV64.site p.code 30 4 [⟨.read, p.header.base + 16#64, 8⟩],
   Snappy.ReadLength.RISCV64.site p.code 34 2 [⟨.write, p.stackAt 88, 8⟩],
   Snappy.ReadLength.RISCV64.site p.code 36 2,
   Snappy.ReadLength.RISCV64.site p.code 38 2,
   Snappy.ReadLength.RISCV64.site p.code 40 4]

theorem headerWord {start : Invocation} (entry : Entry start) (offset : Nat) (within : offset + 8 ≤ 24) :
    start.place.header.contains (start.place.header.base + BitVec.ofNat 64 offset) 8 :=
  containsOffset (entry.headerValid) (Nat.le_trans within entry.headerSize) (by decide)

theorem headerWordAligned {start : Invocation} (entry : Entry start) {offset : Nat} (within : offset + 8 ≤ 24)
    (over : offset % 8 = 0) : (start.place.header.base + BitVec.ofNat 64 offset).toNat % 8 = 0 := by
  have valid := entry.headerValid
  have inside := entry.headerSize
  rw [byteOffsetNat valid (by omega), Nat.add_mod, entry.headerAlign, over]

theorem headerWordInMemory {start : Invocation} (entry : Entry start) (c : Cursor start) {offset : Nat}
    (within : offset + 8 ≤ 24) :
    c.memory.read64 (start.place.header.base + BitVec.ofNat 64 offset) =
      start.memory.read64 (start.place.header.base + BitVec.ofNat 64 offset) := by
  apply SnappyProofs.ARM64Memory.read64_eq_of_cells
  intro i small
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  apply c.cells _
  have inHeader := containsOffset entry.headerValid (by have := entry.headerSize; omega : offset + i + 1 ≤ start.place.header.size) (by decide : 0 < 1)
  intro touches
  rcases touches with stack | output
  · exact separatedPoint (entry.stackSeparate _ (by simp)) stack inHeader
  · exact separatedPoint (entry.outputSeparate _ (by simp)) output inHeader

/-- The two descriptor words are prepared in the caller-owned private frame. -/
theorem localSpanWords (start : Invocation) :
    (beforeReaderMemory start).read64 (start.place.stackAt 80) = start.place.input.base ∧
    (beforeReaderMemory start).read64 (start.place.stackAt 88) = countWord start ∧
    FrameSaved start (beforeReaderMemory start) := by
  have first := stackSlotRead start.place (localSpanMemory start) 10 11 (countWord start) (by decide) (by decide)
  have atStart : (localSpanMemory start).read64 (start.place.stackAt 80) = start.place.input.base :=
    SnappyProofs.ARM64Memory.write64_read64_same _ _ _
  refine ⟨?_, SnappyProofs.ARM64Memory.write64_read64_same _ _ _, ?_⟩
  · exact (show (beforeReaderMemory start).read64 (start.place.stackAt 80) = _ from first).trans atStart
  · have firstSaved := (frameSaved start).writeLocal (slot := 10) (by decide) (by decide) start.place.input.base
    exact firstSaved.writeLocal (slot := 11) (by decide) (by decide) (countWord start)

@[simp] theorem registerAdvance (cpu : CPU) (size : Nat) (reg : Reg) : (cpu.advance size).reg reg = cpu.reg reg := rfl

private theorem eventAt {p : Placement} {cpu : CPU} {site : Site} {offset width : Nat} {data : Event}
    (pc : cpu.pc = p.code + BitVec.ofNat 64 offset) (bytes : site.2.1.bytes.length = width)
    (access : wrapperData cpu site.2.2 = data) :
    observed cpu site = Snappy.ReadLength.RISCV64.site p.code offset width data := by
  unfold observed Snappy.ReadLength.RISCV64.site
  rw [pc, bytes, access]

theorem setupSpanHeader {start : Invocation} (entry : Entry start) (cursor : Cursor start)
    (cpu : cursor.cpu = frameCPU start 9) (memory : cursor.memory = frameMemory start 9) :
    ∃ after : Cursor start, Path start.place.code (setupTrace start.place |>.take 4)
      cursor.machine after.machine ∧ after.cpu = (payloadCPU start).advance 2 ∧ after.memory = localSpanMemory start := by
  let first := reviewed 20
  have pc20 : cursor.cpu.pc = start.place.code + 20#64 := by
    rw [cpu]
    simp [frameCPU, CPU.advance, CPU.put, entry.pc]
  have arg : cursor.cpu.reg 11 = start.place.output := by
    rw [cpu]
    simpa [frameCPU, reg_put] using (show start.view.reg 11#5 = start.place.output from entry.outputArg)
  obtain ⟨moved, step1, regs1, mem1⟩ := advanceRegister entry cursor (site := first) rfl pc20
    (retireMove cursor.machine cursor.cpu cursor.registers 9 11) (keepsWrite cursor.cpu 9 _ (by decide))
  have movedCPU : moved.cpu = saveOutputCPU start := by rw [regs1, arg, cpu]; rfl
  have event1 : observed cursor.cpu first = Snappy.ReadLength.RISCV64.site start.place.code 20 2 :=
    eventAt pc20 rfl rfl
  let second := reviewed 22
  have pc22 : moved.cpu.pc = start.place.code + 22#64 := by
    rw [movedCPU]
    simp [saveOutputCPU, frameCPU, CPU.advance, CPU.put, entry.pc, BitVec.add_assoc]
  have header : moved.cpu.reg 10 = start.place.header.base := by
    rw [movedCPU]
    simpa [saveOutputCPU, frameCPU, reg_put] using (show start.view.reg 10#5 = start.place.header.base from entry.headerArg)
  have ownedWord : Readable start.place (moved.cpu.reg 10 + (8 : BitVec 12).signExtend 64) 8 := by
    rw [header]
    exact Or.inl (headerWord entry 8 (by decide))
  have alignment : (moved.cpu.reg 10 + (8 : BitVec 12).signExtend 64).toNat % 8 = 0 := by
    rw [header]
    exact headerWordAligned entry (offset := 8) (by decide) (by decide)
  obtain ⟨loaded, step2, regs2, mem2⟩ := loadWordAt entry moved (site := second) rfl pc22 10 5 8
    ⟨rfl, rfl⟩ ownedWord alignment (by decide)
  have pointer := headerWordInMemory entry moved (offset := 8) (by decide)
  have loadedCPU : loaded.cpu = loadOffsetCPU start := by
    rw [regs2, header]
    change (moved.cpu.put 5 (moved.memory.read64 (start.place.header.base + 8#64))).advance 4 = _
    rw [pointer, movedCPU]
    rfl
  have event2 : observed moved.cpu second = Snappy.ReadLength.RISCV64.site start.place.code 22 4
      [⟨.read, start.place.header.base + 8#64, 8⟩] := by
    apply eventAt pc22 rfl
    change ([⟨.read, moved.cpu.reg 10 + 8#64, 8⟩] : Event) = _
    rw [header]
  let third := reviewed 26
  have pc26 : loaded.cpu.pc = start.place.code + 26#64 := by
    rw [loadedCPU]
    simp [loadOffsetCPU, saveOutputCPU, frameCPU, CPU.advance, CPU.put, entry.pc, BitVec.add_assoc]
  have actualPointer : loaded.cpu.reg 5 + loaded.cpu.reg 10 = start.place.input.base := by
    rw [loadedCPU]
    have relative := entry.payloadOffset
    rw [BitVec.add_comm start.place.header.base] at relative
    have input : start.view.reg 10#5 = start.place.header.base := entry.headerArg
    simpa [loadOffsetCPU, saveOutputCPU, frameCPU, reg_put, input, payloadOffsetWord] using relative
  obtain ⟨pointed, step3, regs3, mem3⟩ := advanceRegister entry loaded (site := third) rfl pc26
    (retireAdd loaded.machine loaded.cpu loaded.registers 5 10) (keepsWrite loaded.cpu 5 _ (by decide))
  have pointedCPU : pointed.cpu = payloadCPU start := by rw [regs3, actualPointer, loadedCPU]; rfl
  have event3 : observed loaded.cpu third = Snappy.ReadLength.RISCV64.site start.place.code 26 2 := eventAt pc26 rfl rfl
  let fourth := reviewed 28
  have pc28 : pointed.cpu.pc = start.place.code + 28#64 := by
    rw [pointedCPU]
    simp [payloadCPU, loadOffsetCPU, saveOutputCPU, frameCPU, CPU.advance, CPU.put, entry.pc, BitVec.add_assoc]
  have stack : pointed.cpu.reg 2 = start.place.stack.base := by
    rw [pointedCPU]
    simp [payloadCPU, loadOffsetCPU, saveOutputCPU, frameCPU, reg_put]
  obtain ⟨target, retained, writeAlign⟩ := frameAddress entry (10 : Fin 14) stack
  change stackAddress pointed.cpu 10 = start.place.stackAt 80 at target
  have inside : start.place.stack.contains (stackAddress pointed.cpu 10) 8 := by
    rw [target]
    exact retained
  obtain ⟨after, step4, regs4, mem4⟩ := storeStackAt entry pointed (site := fourth) rfl pc28 10 5
    ⟨rfl, rfl⟩ inside (target.symm ▸ writeAlign)
  have event4 : observed pointed.cpu fourth = Snappy.ReadLength.RISCV64.site start.place.code 28 2
      [⟨.write, start.place.stackAt 80, 8⟩] := by
    apply eventAt pc28 rfl
    change ([⟨.write, stackAddress pointed.cpu 10, 8⟩] : Event) = _
    rw [target]
  have pointerValue : pointed.cpu.reg 5 = start.place.input.base := by
    rw [pointedCPU]
    simp [payloadCPU, reg_put]
  refine ⟨after, ?_, by rw [regs4, pointedCPU], ?_⟩
  · rw [event1] at step1
    rw [event2] at step2
    rw [event3] at step3
    rw [event4] at step4
    exact .cons step1 (.cons step2 (.cons step3 (.cons step4 (.empty _ _))))
  · rw [mem4, target, pointerValue, mem3, mem2, mem1, memory]
    rfl

theorem setupSpanCount {start : Invocation} (entry : Entry start) (cursor : Cursor start)
    (cpu : cursor.cpu = (payloadCPU start).advance 2) (memory : cursor.memory = localSpanMemory start) :
    ∃ after : Cursor start, Path start.place.code ((setupTrace start.place).drop 4 |>.take 2)
      cursor.machine after.machine ∧ after.cpu = (countCPU start).advance 2 ∧ after.memory = beforeReaderMemory start := by
  let countSite := reviewed 30
  have pc30 : cursor.cpu.pc = start.place.code + 30#64 := by
    rw [cpu]
    simp [payloadCPU, loadOffsetCPU, saveOutputCPU, frameCPU, CPU.advance, CPU.put, entry.pc, BitVec.add_assoc]
  have header : cursor.cpu.reg 10 = start.place.header.base := by
    rw [cpu]
    simpa [payloadCPU, loadOffsetCPU, saveOutputCPU, frameCPU, reg_put] using
      (show start.view.reg 10#5 = start.place.header.base from entry.headerArg)
  have owns : Readable start.place (cursor.cpu.reg 10 + (16 : BitVec 12).signExtend 64) 8 := by
    rw [header]
    exact Or.inl (headerWord entry 16 (by decide))
  have aligned : (cursor.cpu.reg 10 + (16 : BitVec 12).signExtend 64).toNat % 8 = 0 := by
    rw [header]
    exact headerWordAligned entry (offset := 16) (by decide) (by decide)
  obtain ⟨loaded, step1, regs1, mem1⟩ := loadWordAt entry cursor (site := countSite) rfl pc30 10 5 16
    ⟨rfl, rfl⟩ owns aligned (by decide)
  have sameLength := headerWordInMemory entry cursor (offset := 16) (by decide)
  have loadedCPU : loaded.cpu = countCPU start := by
    rw [regs1, header]
    change (cursor.cpu.put 5 (cursor.memory.read64 (start.place.header.base + 16#64))).advance 4 = _
    rw [sameLength, cpu]
    rfl
  have event1 : observed cursor.cpu countSite = Snappy.ReadLength.RISCV64.site start.place.code 30 4
      [⟨.read, start.place.header.base + 16#64, 8⟩] := by
    apply eventAt pc30 rfl
    change ([⟨.read, cursor.cpu.reg 10 + 16#64, 8⟩] : Event) = _
    rw [header]
  let storeSite := reviewed 34
  have pc34 : loaded.cpu.pc = start.place.code + 34#64 := by
    rw [loadedCPU]
    simp [countCPU, payloadCPU, loadOffsetCPU, saveOutputCPU, frameCPU, CPU.advance, CPU.put, entry.pc, BitVec.add_assoc]
  have stack : loaded.cpu.reg 2 = start.place.stack.base := by
    rw [loadedCPU]
    simp [countCPU, payloadCPU, loadOffsetCPU, saveOutputCPU, frameCPU, reg_put]
  obtain ⟨target, inside, writeAlign⟩ := frameAddress entry (11 : Fin 14) stack
  change stackAddress loaded.cpu 11 = start.place.stackAt 88 at target
  obtain ⟨stored, step2, regs2, mem2⟩ := storeStackAt entry loaded (site := storeSite) rfl pc34 11 5
    ⟨rfl, rfl⟩ (target.symm ▸ inside) (target.symm ▸ writeAlign)
  have event2 : observed loaded.cpu storeSite = Snappy.ReadLength.RISCV64.site start.place.code 34 2
      [⟨.write, start.place.stackAt 88, 8⟩] := by
    apply eventAt pc34 rfl
    change ([⟨.write, stackAddress loaded.cpu 11, 8⟩] : Event) = _
    rw [target]
  have countValue : loaded.cpu.reg 5 = countWord start := by rw [loadedCPU]; simp [countCPU, reg_put]
  refine ⟨stored, ?_, by rw [regs2, loadedCPU], ?_⟩
  · rw [event1] at step1
    rw [event2] at step2
    exact .cons step1 (.cons step2 (.empty _ _))
  · rw [mem2, target, countValue, mem1, memory]
    rfl

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 5000 in
theorem setupReaderArguments {start : Invocation} (entry : Entry start) (cursor : Cursor start)
    (cpu : cursor.cpu = (countCPU start).advance 2) (memory : cursor.memory = beforeReaderMemory start) :
    ∃ after : Cursor start, Path start.place.code (setupTrace start.place |>.drop 6)
      cursor.machine after.machine ∧ after.cpu = beforeReaderCPU start ∧ after.memory = beforeReaderMemory start := by
  let spanSite := reviewed 36
  have pc36 : cursor.cpu.pc = start.place.code + 36#64 := by
    rw [cpu]
    simp [countCPU, payloadCPU, loadOffsetCPU, saveOutputCPU, frameCPU, CPU.advance, CPU.put, entry.pc, BitVec.add_assoc]
  have addressSpan : cursor.cpu.reg 2 + (stackArgImmediate 20).signExtend 64 = start.place.stackAt 80 := by
    rw [cpu]
    simp [countCPU, payloadCPU, loadOffsetCPU, saveOutputCPU, frameCPU, reg_put, Placement.stackAt, stackArgImmediate]
  obtain ⟨span, step1, regs1, mem1⟩ := advanceRegister entry cursor (site := spanSite) rfl pc36
    (retireStackArgument cursor.machine cursor.cpu cursor.registers 2 10 20 rfl) (keepsWrite cursor.cpu 10 _ (by decide))
  have spanView : span.cpu = spanCPU start := by
    rw [regs1, addressSpan, cpu]
    rfl
  have event1 : observed cursor.cpu spanSite = Snappy.ReadLength.RISCV64.site start.place.code 36 2 := eventAt pc36 rfl rfl
  let resultSite := reviewed 38
  have pc38 : span.cpu.pc = start.place.code + 38#64 := by
    rw [regs1]
    change cursor.cpu.pc + 2#64 = _
    rw [pc36, BitVec.add_assoc]
    rfl
  have addressResult : span.cpu.reg 2 + (stackArgImmediate 24).signExtend 64 = start.place.stackAt 96 := by
    rw [spanView]
    simp [spanCPU, countCPU, payloadCPU, loadOffsetCPU, saveOutputCPU, frameCPU, reg_put, Placement.stackAt, stackArgImmediate]
  obtain ⟨out, step2, regs2, mem2⟩ := advanceRegister entry span (site := resultSite) rfl pc38
    (retireStackArgument span.machine span.cpu span.registers 3 11 24 rfl) (keepsWrite span.cpu 11 _ (by decide))
  have outView : out.cpu = resultCPU start := by
    rw [regs2, addressResult, spanView]
    rfl
  have event2 : observed span.cpu resultSite = Snappy.ReadLength.RISCV64.site start.place.code 38 2 := eventAt pc38 rfl rfl
  let readerSite := reviewed 40
  have pc40 : out.cpu.pc = start.place.code + 40#64 := by
    rw [regs2]
    change span.cpu.pc + 2#64 = _
    rw [pc38, BitVec.add_assoc]
    rfl
  have callAddress : out.cpu.pc + ((-1960 : BitVec 21).signExtend 64) = readerBase start.place.code := by
    rw [pc40, readerBase, BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  have returnPC : (out.cpu.advance 4).pc = start.place.code + 44#64 := by
    change out.cpu.pc + 4#64 = _
    rw [pc40, BitVec.add_assoc]
    rfl
  have targetEven : Sail.BitVec.access (readerBase start.place.code) 0 = 0#1 := by
    have baseEven : start.place.code.toNat % 2 = 0 := by have := entry.codeAlign; omega
    rw [readerBase, BitVec.sub_eq_add_neg]
    exact Snappy.ReadLength.RISCV64.pcEven_offset baseEven (by decide : (-1920#64 : Addr).toNat % 2 = 0)
  have features := cursorProfile entry out
  have linked := retireLinkedCall out.machine out.cpu out.registers (-1960) _ features.misaValue (by decide +kernel)
    (callAddress.symm ▸ targetEven)
  have preserves : Keeps out.cpu {out.cpu.put 1 (out.cpu.advance 4).pc with
      pc := out.cpu.pc + (-1960 : BitVec 21).signExtend 64} :=
    keepsSetPC (keepsWrite out.cpu 1 (out.cpu.advance 4).pc (by decide)) _
  obtain ⟨after, step3, regs3, mem3⟩ := advanceRegister entry out (site := readerSite) rfl pc40 linked preserves
  have event3 : observed out.cpu readerSite = Snappy.ReadLength.RISCV64.site start.place.code 40 4 := eventAt pc40 rfl rfl
  refine ⟨after, ?_, ?_, ?_⟩
  · rw [event1] at step1
    rw [event2] at step2
    rw [event3] at step3
    exact .cons step1 (.cons step2 (.cons step3 (.empty _ _)))
  · rw [regs3, callAddress, returnPC, outView]
    rfl
  · rw [mem3, mem2, mem1, memory]

def beforeReaderTrace (p : Placement) : List Event :=
  (Snappy.ReadLength.RISCV64.site p.code 0 2 :: (List.range 9).map (frameSaveEvent p)) ++ setupTrace p

theorem setupReplay {start : Invocation} (entry : Entry start) : ∃ after : Cursor start,
    Path start.place.code (beforeReaderTrace start.place) start.machine after.machine ∧
      after.cpu = beforeReaderCPU start ∧ after.memory = beforeReaderMemory start := by
  obtain ⟨framed, frame, registers, memory⟩ := frameReplay entry
  obtain ⟨span, first, prepared, spanMemory⟩ := setupSpanHeader entry framed registers memory
  obtain ⟨count, words, positioned, countMemory⟩ := setupSpanCount entry span prepared spanMemory
  obtain ⟨final, call, view, value⟩ := setupReaderArguments entry count positioned countMemory
  exact ⟨final, frame.append (first.append (words.append call)), view, value⟩

end Snappy.Uncompress.RISCV64

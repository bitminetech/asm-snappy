import SnappyProofs.FrameUncompress.X86_64LocalRows
import SnappyProofs.FrameUncompress.X86_64BlockEntry
import SnappyProofs.FrameUncompress.X86_64TagGate

namespace Snappy.FrameUncompress.X86_64

open X86
open Snappy.ReadLength.X86_64 (Access Region)
open Snappy.GetUncompressedLength.X86_64 (readOtherWord readSize_writeSize_q)

namespace Decoder

open Snappy.UncompressBlock.X86_64 (sourceBase sourceSize outputBase outputSize callerLink)

private def outputArg : Instr := ⟨.lea .q .rsi (direct .rsp 16), 5⟩
private def blockCall : Instr := ⟨.call (.rel (-2836#64)), 5⟩

set_option maxRecDepth 25000 in
private theorem rows :
    CheckedRow 376 ⟨.lea .q .rdx (indexed .r14 .rbp 24), 5⟩ ∧
    CheckedRow 381 (storeLocal 16 .rdx 5) ∧ CheckedRow 386 (storeLocal 24 .rax 5) ∧
    CheckedRow 391 ⟨.mov .q (.reg .rdi) (.reg .rsp), 3⟩ ∧
    CheckedRow 394 outputArg ∧ CheckedRow 399 blockCall := by decide +kernel

def setupEvents (p : Placement) : List (List Access) :=
  [fetchEvent p.code 376 5, localStoreEvent p 381 16 5, localStoreEvent p 386 24 5,
    fetchEvent p.code 391 3, fetchEvent p.code 394 5, callEvent p 399]

structure Setup (start : Invocation) (s : Cpu) (src dst : Region) : Prop where
  pc : s.rip = start.place.code + 376#64
  live : s.ms = none
  direction : s.flags.df = false
  memory : CellFrame start s.mem
  stack : s.regs.rsp = start.place.frameStart + 8#64
  source : s.mem.readSize .q (start.place.frameStart + 8#64) = src.base
  sourceSize : (s.mem.readSize .q (start.place.frameStart + 16#64)).toNat = src.size
  dest : s.regs.r14 + s.regs.rbp + 24#64 = dst.base
  destSize : s.regs.rax.toNat = dst.size
  inputWithin : start.place.framedBytes.contains src.base src.size
  outputWithin : start.place.outputBytes.contains dst.base dst.size

set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
theorem replaySetupDetailed {start : Invocation} (entry : Entry start) {s : Cpu} {src dst : Region}
    (ready : Setup start s src dst) :
    ∃ final, Path start.place.code (setupEvents start.place) s final ∧ Ready start final src dst ∧
      final.mem = ((s.mem.writeSize .q (start.place.frameStart + 24#64) dst.base).writeSize .q
        (start.place.frameStart + 32#64) s.regs.rax).writeSize .q start.place.frameStart (start.place.code + 404#64) ∧
      (∀ r : GPR, r ≠ .rdx → r ≠ .rdi → r ≠ .rsi → r ≠ .rsp → final.regs.get r = s.regs.get r) ∧
      Snappy.UncompressBlock.X86_64.preserved final = Snappy.UncompressBlock.X86_64.preserved s := by
  obtain ⟨r0, r1, r2, r3, r4, r5⟩ := rows
  let a := move s 5 .q .rdx (s.regs.r14 + s.regs.rbp + 24#64)
  let b := localStoreState start.place a 16 .rdx 5
  let c := localStoreState start.place b 24 .rax 5
  let d := move c 3 .q .rdi (start.place.frameStart + 8#64)
  let e := move d 5 .q .rsi (start.place.frameStart + 24#64)
  let final := (e.push .q (start.place.code + 404#64)).setRip (blockBase start.place.code)
  have aPC : a.rip = start.place.code + 381#64 := by
    change s.rip + 5#64 = _
    rw [ready.pc, BitVec.add_assoc] <;> rfl
  have bPC : b.rip = start.place.code + 386#64 := by
    change a.rip + 5#64 = _
    rw [aPC, BitVec.add_assoc] <;> rfl
  have cPC : c.rip = start.place.code + 391#64 := by
    change b.rip + 5#64 = _
    rw [bPC, BitVec.add_assoc] <;> rfl
  have dPC : d.rip = start.place.code + 394#64 := by
    change c.rip + 3#64 = _
    rw [cPC, BitVec.add_assoc] <;> rfl
  have ePC : e.rip = start.place.code + 399#64 := by
    change d.rip + 5#64 = _
    rw [dPC, BitVec.add_assoc] <;> rfl
  have p0 := fetchOnlyRow (before := s) (after := a) entry r0 ready.memory ready.pc ready.live ready.live
    (addressIndexed s ready.live .rdx .r14 .rbp 24 5) rfl
  have ⟨p1, bCells⟩ := localStoreRow entry r1 aPC ready.live ready.memory ready.stack (by decide)
  have ⟨p2, cCells⟩ := localStoreRow entry r2 bPC ready.live bCells ready.stack (by decide)
  have dStep : step ⟨.mov .q (.reg .rdi) (.reg .rsp), 3⟩ c = d := by
    have native := moveWord c ready.live .rdi .rsp 3
    change step _ c = move c 3 .q .rdi s.regs.rsp at native
    rwa [ready.stack] at native
  have eStep : step outputArg d = e := by
    have live : d.ms = none := ready.live
    have address : d.regs.rsp + 16#64 = start.place.frameStart + 24#64 := by
      change s.regs.rsp + 16#64 = _
      rw [ready.stack, BitVec.add_assoc] <;> rfl
    have native : step outputArg d = move d 5 .q .rsi (d.regs.rsp + 16#64) := by
      simp [outputArg, step, Cpu.stopped, live, move, direct, Ea.offset, Regs.get]
    rwa [address] at native
  have p3 := fetchOnlyRow (before := c) (after := d) entry r3 cCells cPC ready.live ready.live dStep rfl
  have p4 := fetchOnlyRow (before := d) (after := e) entry r4 cCells dPC ready.live ready.live eStep rfl
  have target : start.place.code + BitVec.ofNat 64 (399 + 5) + (-2836#64) = start.place.blockCode.base := by
    change start.place.code + 404#64 + (-2836#64) = start.place.code - 2432#64
    bv_omega
  obtain ⟨p5, mem, cells, stack⟩ := callRow (callee := start.place.blockCode) entry r5 ePC ready.live cCells
    ready.stack (by simp [Placement.codeRegions]) (by change 0 < 385; decide) target
  change Path start.place.code [callEvent start.place 399] e final at p5
  have written : final.mem = ((s.mem.writeSize .q (start.place.frameStart + 24#64) dst.base).writeSize .q
        (start.place.frameStart + 32#64) s.regs.rax).writeSize .q start.place.frameStart (start.place.code + 404#64) := by
    have before : e.mem = (s.mem.writeSize .q (start.place.frameStart + 24#64)
        (s.regs.r14 + s.regs.rbp + 24#64)).writeSize .q (start.place.frameStart + 32#64) s.regs.rax := rfl
    rw [show final.mem = e.mem.writeSize .q start.place.frameStart (start.place.code + 404#64) from mem,
      before, ready.dest]
  refine ⟨final, p0.append (p1.append (p2.append (p3.append (p4.append p5)))),
    ⟨rfl, ready.live, cells, ready.direction, stack, rfl, rfl, ?_, ?_, ?_, ?_, ready.inputWithin, ready.outputWithin, ?_⟩,
    written, ?_, rfl⟩
  · change final.mem.readSize .q (start.place.frameStart + 8#64) = _
    rw [written, readOtherWord _ (localWordApartFromCall entry (l := 8) (by decide) (by decide)),
      readOtherWord _ (localWordsApart entry (l := 8) (r := 32) (by decide) (by decide) (by decide)),
      readOtherWord _ (localWordsApart entry (l := 8) (r := 24) (by decide) (by decide) (by decide)), ready.source]
  · change (final.mem.readSize .q (start.place.frameStart + 8#64 + 8#64)).toNat = _
    rw [BitVec.add_assoc]
    change (final.mem.readSize .q (start.place.frameStart + 16#64)).toNat = _
    rw [written, readOtherWord _ (localWordApartFromCall entry (l := 16) (by decide) (by decide)),
      readOtherWord _ (localWordsApart entry (l := 16) (r := 32) (by decide) (by decide) (by decide)),
      readOtherWord _ (localWordsApart entry (l := 16) (r := 24) (by decide) (by decide) (by decide)), ready.sourceSize]
  · change final.mem.readSize .q (start.place.frameStart + 24#64) = _
    rw [written, readOtherWord _ (localWordApartFromCall entry (l := 24) (by decide) (by decide)),
      readOtherWord _ (localWordsApart entry (l := 24) (r := 32) (by decide) (by decide) (by decide)), readSize_writeSize_q]
  · change (final.mem.readSize .q (start.place.frameStart + 24#64 + 8#64)).toNat = _
    rw [BitVec.add_assoc]
    change (final.mem.readSize .q (start.place.frameStart + 32#64)).toNat = _
    rw [written, readOtherWord _ (localWordApartFromCall entry (l := 32) (by decide) (by decide)),
      readSize_writeSize_q, ready.destSize]
  · change final.mem.readSize .q final.regs.rsp = _
    rw [show final.regs.rsp = start.place.frameStart from stack, written, readSize_writeSize_q]
  · intro r notValue notInput notOutput notStack
    cases r <;> first | contradiction | rfl

theorem replaySetup {start : Invocation} (entry : Entry start) {s : Cpu} {src dst : Region}
    (ready : Setup start s src dst) :
    ∃ final, Path start.place.code (setupEvents start.place) s final ∧ Ready start final src dst ∧
      final.mem = ((s.mem.writeSize .q (start.place.frameStart + 24#64) dst.base).writeSize .q
        (start.place.frameStart + 32#64) s.regs.rax).writeSize .q start.place.frameStart (start.place.code + 404#64) ∧
      (∀ r : GPR, r ≠ .rdx → r ≠ .rdi → r ≠ .rsi → r ≠ .rsp → final.regs.get r = s.regs.get r) := by
  obtain ⟨final, ran, prepared, memory, kept, _⟩ := replaySetupDetailed entry ready
  exact ⟨final, ran, prepared, memory, kept⟩

set_option maxRecDepth 25000 in
private theorem exitRows : CheckedRow 404 (testWord .rax 3) ∧ CheckedRow 407 ⟨.jcc .ne 89, 2⟩ := by decide +kernel

def returnEvents (p : Placement) : List (List Access) := [fetchEvent p.code 404 3, fetchEvent p.code 407 2]

theorem replayReturnDetailed {start : Invocation} (entry : Entry start) {s : Cpu}
    (pc : s.rip = start.place.code + 404#64) (live : s.ms = none) (memory : CellFrame start s.mem) :
    ∃ final, Path start.place.code (returnEvents start.place) s final ∧ final.ms = none ∧ final.regs = s.regs ∧
      final.mem = s.mem ∧ (final.rip = start.place.code + (if s.regs.rax = 0#64 then 409#64 else 498#64)) ∧
      Snappy.UncompressBlock.X86_64.preserved final = Snappy.UncompressBlock.X86_64.preserved s := by
  let a := testedWord s .rax 3
  let final := a.setRip (start.place.code + BitVec.ofNat 64 (if Cc.ne.eval a.flags then 498 else 407 + 2))
  have aPC : a.rip = start.place.code + 407#64 := by
    change s.rip + 3#64 = _
    rw [pc, BitVec.add_assoc] <;> rfl
  have p0 := fetchOnlyRow (before := s) (after := a) entry exitRows.1 memory pc live live
    (testWordStep s .rax 3 live) rfl
  have p1 := conditionalRow entry exitRows.2 aPC live memory
    (show BitVec.ofNat 64 (407 + 2) + 89 = 498#64 by decide +kernel) (by decide : 498 < 567)
  change Path start.place.code [fetchEvent start.place.code 407 2] a final at p1
  refine ⟨final, p0.append p1, live, rfl, rfl, ?_, rfl⟩
  change start.place.code + BitVec.ofNat 64 (if !a.flags.zf then 498 else 407 + 2) = _
  rw [testedWordZero]
  change start.place.code + BitVec.ofNat 64 (if !decide (s.regs.rax = 0#64) then 498 else 407 + 2) = _
  by_cases ok : s.regs.rax = 0#64 <;> simp [ok]

theorem replayReturn {start : Invocation} (entry : Entry start) {s : Cpu}
    (pc : s.rip = start.place.code + 404#64) (live : s.ms = none) (memory : CellFrame start s.mem) :
    ∃ final, Path start.place.code (returnEvents start.place) s final ∧ final.ms = none ∧ final.regs = s.regs ∧
      final.mem = s.mem ∧ final.rip = start.place.code + (if s.regs.rax = 0#64 then 409#64 else 498#64) := by
  obtain ⟨final, ran, working, registers, mem, next, _⟩ := replayReturnDetailed entry pc live memory
  exact ⟨final, ran, working, registers, mem, next⟩

end Decoder

end Snappy.FrameUncompress.X86_64

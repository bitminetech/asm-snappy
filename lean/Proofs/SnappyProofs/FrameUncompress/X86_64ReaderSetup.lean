import SnappyProofs.FrameUncompress.X86_64ReaderEntry
import SnappyProofs.FrameUncompress.X86_64ControlRows

namespace Snappy.FrameUncompress.X86_64

open X86
open Snappy.ReadLength.X86_64 (Access containsOffset distinctAddresses Region)
open Snappy.GetUncompressedLength.X86_64 (WordDisjoint readOtherWord readSize_writeSize_q)

private def putSource : Instr := ⟨.mov .q (.mem (direct .rsp)) (.reg .rsi), 4⟩
private def putLength : Instr := ⟨.mov .q (.mem (direct .rsp 8)) (.reg .rdi), 5⟩
private def descriptorArg : Instr := ⟨.mov .q (.reg .rdi) (.reg .rsp), 3⟩
private def resultArg : Instr := ⟨.lea .q .rsi (direct .rsp 16), 5⟩
private def readerCall : Instr := ⟨.call (.rel 18446744073709548783#64), 5⟩

set_option maxRecDepth 25000 in
private theorem setupSites : CheckedRow 299 putSource ∧ CheckedRow 303 putLength ∧
    CheckedRow 308 descriptorArg ∧ CheckedRow 311 resultArg ∧ CheckedRow 316 readerCall := by
  decide +kernel

private theorem leaDirect (s : Cpu) (live : s.ms = none) :
    step resultArg s = move s 5 .q .rsi (s.regs.rsp + 16#64) := by
  simp [resultArg, step, Cpu.stopped, live, move, direct, Ea.offset, Regs.get]

set_option linter.unusedSimpArgs false in
private theorem readerCallEffect {start : Invocation} (entry : Entry start) {s : Cpu}
    (pc : s.rip = start.place.code + 316#64) (live : s.ms = none) :
    step readerCall s = (s.push .q (start.place.code + 321#64)).setRip (readerBase start.place.code) := by
  have fall : s.rip + 5#64 = start.place.code + 321#64 := by rw [pc, BitVec.add_assoc]; rfl
  have known : start.place.readerCode ∈ start.place.codeRegions := by simp [Placement.codeRegions]
  have target : s.rip + 5#64 + 18446744073709548783#64 = readerBase start.place.code := by
    rw [fall, BitVec.add_assoc]
    change start.place.code + (-2512#64) = start.place.code - 2512#64
    rw [BitVec.sub_eq_add_neg]
  have valid : canonical (s.rip + 5#64 + 18446744073709548783#64) = true := by
    rw [target]
    have c := (entry.codeValid known).2 0 (by change 0 < 79; decide)
    change canonical (readerBase start.place.code + 0#64) = true at c
    simpa only [BitVec.add_zero] using c
  have call : step readerCall s = (s.push .q (s.rip + 5#64)).setRip (s.rip + 5#64 + 18446744073709548783#64) := by
    simp [readerCall, step, Cpu.stopped, live, valid, Cpu.setRip]
  rw [target, fall] at call
  exact call

theorem localWordsDisjoint {start : Invocation} (entry : Entry start) {left right : Nat}
    (leftFits : left + 8 ≤ 112) (rightFits : right + 8 ≤ 112) (order : left + 8 ≤ right ∨ right + 8 ≤ left) :
    WordDisjoint (localSlot start.place left 8).base (localSlot start.place right 8).base := by
  intro i hi j hj same
  have apart := localSeparate entry (left := left) (right := right) (m := 8) (n := 8) (by omega) (by omega) order
  have whole := entry.mutableValid (region := start.place.scratch) (by simp [Placement.mutable])
  have localValid (offset : Nat) (fits : offset + 8 ≤ 112) : (localSlot start.place offset 8).valid :=
    Snappy.GetUncompressedLength.X86_64.validSubregion whole (localOwned entry fits (by decide))
  have readLane := containsOffset (localValid left leftFits) (offset := i) (width := 1)
    (by change i + 1 ≤ 8; omega) (by decide)
  have writeLane := containsOffset (localValid right rightFits) (offset := j) (width := 1)
    (by change j + 1 ≤ 8; omega) (by decide)
  exact distinctAddresses apart readLane (same.symm ▸ writeLane)

def readerSetupEvents (p : Placement) : List (List Access) :=
  [fetchEvent p.code 299 4 ++ [⟨.write, p.frameStart + 8#64, 8⟩],
    fetchEvent p.code 303 5 ++ [⟨.write, p.frameStart + 16#64, 8⟩],
    fetchEvent p.code 308 3, fetchEvent p.code 311 5,
    fetchEvent p.code 316 5 ++ [⟨.write, p.frameStart, 8⟩]]

structure ReaderSetup (start : Invocation) (s : Cpu) (used : Nat) (bytes : List UInt8) : Prop where
  pc : s.rip = start.place.code + 299#64
  live : s.ms = none
  direction : s.flags.df = false
  memory : CellFrame start s.mem
  stack : s.regs.rsp = start.place.frameStart + 8#64
  payload : s.regs.rsi = start.place.data + BitVec.ofNat 64 used
  length : s.regs.rdi.toNat = bytes.length
  bound : used + bytes.length ≤ start.place.bytes.size
  source : ∀ j b, bytes[j]? = some b → ∃ fits : used + j < start.place.bytes.size, start.place.bytes[used + j]'fits = b

private theorem bytesAtPayload {start : Invocation} (entry : Entry start) {cpu : Cpu} (memory : CellFrame start cpu.mem)
    {used : Nat} {bytes : List UInt8}
    (all : ∀ j b, bytes[j]? = some b → ∃ fits : used + j < start.place.bytes.size, start.place.bytes[used + j]'fits = b) :
    ∀ j b, bytes[j]? = some b → cpu.mem.read
      (start.place.data + BitVec.ofNat 64 used + BitVec.ofNat 64 j) = b.toBitVec := by
  intro j b occupies
  obtain ⟨inside, value⟩ := all j b occupies
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, sourceByte entry memory _ inside, value]

set_option maxRecDepth 25000 in
set_option maxHeartbeats 12000000 in
theorem replayReaderSetupDetailed {start : Invocation} (entry : Entry start) {s : Cpu} {used : Nat} {bytes : List UInt8}
    (ready : ReaderSetup start s used bytes) :
    ∃ final, Path start.place.code (readerSetupEvents start.place) s final ∧
      ReaderReady start final used bytes ∧
      final.mem = ((s.mem.writeSize .q (start.place.frameStart + 8#64) s.regs.rsi).writeSize .q
        (start.place.frameStart + 16#64) s.regs.rdi).writeSize .q start.place.frameStart
          (start.place.code + 321#64) ∧
      Snappy.UncompressBlock.X86_64.preserved final = Snappy.UncompressBlock.X86_64.preserved s ∧
      (∀ r : GPR, r ≠ .rdi → r ≠ .rsi → r ≠ .rsp → final.regs.get r = s.regs.get r) := by
  let a := store s 4 .q (start.place.frameStart + 8#64) s.regs.rsi
  let b := store a 5 .q (start.place.frameStart + 16#64) s.regs.rdi
  let c := move b 3 .q .rdi (start.place.frameStart + 8#64)
  let d := move c 5 .q .rsi (start.place.frameStart + 24#64)
  let final := (d.push .q (start.place.code + 321#64)).setRip (readerBase start.place.code)
  have aPC : a.rip = start.place.code + 303#64 := by
    change s.rip + 4#64 = _
    rw [ready.pc, BitVec.add_assoc] <;> rfl
  have bPC : b.rip = start.place.code + 308#64 := by
    change a.rip + 5#64 = _
    rw [aPC, BitVec.add_assoc] <;> rfl
  have cPC : c.rip = start.place.code + 311#64 := by
    change b.rip + 3#64 = _
    rw [bPC, BitVec.add_assoc] <;> rfl
  have dPC : d.rip = start.place.code + 316#64 := by
    change c.rip + 5#64 = _
    rw [cPC, BitVec.add_assoc] <;> rfl
  have stack16 : a.regs.rsp + 8#64 = start.place.frameStart + 16#64 := by
    change s.regs.rsp + 8#64 = _
    rw [ready.stack, BitVec.add_assoc] <;> rfl
  have stack24 : c.regs.rsp + 16#64 = start.place.frameStart + 24#64 := by
    change s.regs.rsp + 16#64 = _
    rw [ready.stack, BitVec.add_assoc] <;> rfl
  have stack0 : d.regs.rsp - 8#64 = start.place.frameStart := by
    change s.regs.rsp - 8#64 = _
    rw [ready.stack, BitVec.add_sub_cancel]
  have scratch : start.place.scratch ∈ start.place.mutable := by simp [Placement.mutable]
  have aKeeps : CellFrame start a.mem := ready.memory.store entry scratch (size := .q)
    (localOwned entry (offset := 8) (by decide) (by decide)) s.regs.rsi
  have bKeeps : CellFrame start b.mem := aKeeps.store entry scratch (size := .q)
    (localOwned entry (offset := 16) (by decide) (by decide)) s.regs.rdi
  have finalMem : final.mem = b.mem.writeSize .q start.place.frameStart (start.place.code + 321#64) := by
    change b.mem.writeSize .q (d.regs.rsp - 8#64) _ = _
    rw [stack0]
  have stays : CellFrame start final.mem := by
    rw [finalMem]
    have owns := localOwned entry (offset := 0) (width := 8) (by decide) (by decide)
    have ownsAt : start.place.scratch.contains start.place.frameStart 8 := by
      simpa only [localSlot, BitVec.add_zero] using owns
    exact bKeeps.store entry scratch (size := .q) ownsAt _
  have eval0 : step putSource s = a := by
    have h := storeWord s ready.live .rsp .rsi 0 4
    change step putSource s = store s 4 .q (s.regs.rsp + 0#64) s.regs.rsi at h
    rw [BitVec.add_zero, ready.stack] at h
    exact h
  have eval1 : step putLength a = b := by
    have h := storeWord a ready.live .rsp .rdi 8 5
    change step putLength a = store a 5 .q (a.regs.rsp + 8#64) s.regs.rdi at h
    rw [stack16] at h
    exact h
  have eval2 : step descriptorArg b = c := by
    have h := moveWord b ready.live .rdi .rsp 3
    change step descriptorArg b = move b 3 .q .rdi s.regs.rsp at h
    rw [ready.stack] at h
    exact h
  have eval3 : step resultArg c = d := by
    rw [leaDirect c ready.live, stack24]
  have ran0 := singleRow (before := s) (after := a) entry setupSites.1 ready.memory ready.pc ready.live ready.live eval0
  have ran1 := singleRow (before := a) (after := b) entry setupSites.2.1 aKeeps aPC ready.live ready.live eval1
  have ran2 := fetchOnlyRow (before := b) (after := c) entry setupSites.2.2.1 bKeeps bPC ready.live ready.live eval2 rfl
  have ran3 := fetchOnlyRow (before := c) (after := d) entry setupSites.2.2.2.1 bKeeps cPC ready.live ready.live eval3 rfl
  have ran4 := singleRow (before := d) (after := final) entry setupSites.2.2.2.2 bKeeps dPC ready.live ready.live
    (readerCallEffect entry dPC ready.live)
  have obs0 : instructionAccesses putSource putSource.len s =
      fetchEvent start.place.code 299 4 ++ [⟨.write, start.place.frameStart + 8#64, 8⟩] := by
    simp only [putSource, instructionAccesses, Snappy.ReadLength.X86_64.instrAccesses, List.append_nil, directAddress, Regs.get]
    change ([⟨.fetch, s.rip, 4⟩, ⟨.write, s.regs.rsp + 0#64, 8⟩] : List Access) = _
    rw [BitVec.add_zero, ready.pc, ready.stack]
    rfl
  have obs1 : instructionAccesses putLength putLength.len a =
      fetchEvent start.place.code 303 5 ++ [⟨.write, start.place.frameStart + 16#64, 8⟩] := by
    simp only [putLength, instructionAccesses, Snappy.ReadLength.X86_64.instrAccesses, List.append_nil, directAddress, Regs.get]
    change ([⟨.fetch, a.rip, 5⟩, ⟨.write, a.regs.rsp + 8#64, 8⟩] : List Access) = _
    rw [aPC, stack16]
    rfl
  have obs4 : instructionAccesses readerCall readerCall.len d =
      fetchEvent start.place.code 316 5 ++ [⟨.write, start.place.frameStart, 8⟩] := by
    change ([⟨.fetch, d.rip, 5⟩, ⟨.write, d.regs.rsp - 8#64, 8⟩] : List Access) = _
    rw [dPC, stack0]
    rfl
  have localDisjoint (left right : Nat) (fitL : left + 8 ≤ 112) (fitR : right + 8 ≤ 112)
      (apart : left + 8 ≤ right ∨ right + 8 ≤ left) :
      WordDisjoint (start.place.frameStart + BitVec.ofNat 64 left) (start.place.frameStart + BitVec.ofNat 64 right) :=
    localWordsDisjoint entry fitL fitR apart
  have wp := localDisjoint 8 0 (by decide) (by decide) (by decide)
  have wl := localDisjoint 16 0 (by decide) (by decide) (by decide)
  simp only [BitVec.add_zero] at wp wl
  refine ⟨final, ?_, ⟨ready.live, ready.direction, stays, rfl, stack0, rfl, rfl, ?_, ?_, ?_, ?_,
    bytesAtPayload entry stays ready.source⟩, finalMem, rfl, ?_⟩
  · rw [obs0] at ran0
    rw [obs1] at ran1
    rw [obs4] at ran4
    exact ran0.append (ran1.append (ran2.append (ran3.append ran4)))
  · rw [finalMem, readOtherWord b.mem wp]
    exact (readOtherWord a.mem (localDisjoint 8 16 (by decide) (by decide) (by decide))).trans
      ((readSize_writeSize_q s.mem _ _).trans ready.payload)
  · rw [finalMem, readOtherWord b.mem wl]
    exact (congrArg BitVec.toNat (readSize_writeSize_q a.mem (start.place.frameStart + 16#64) s.regs.rdi)).trans ready.length
  · rw [finalMem, readSize_writeSize_q]
  · have region : start.place.framedBytes ∈ start.place.borrowed := by simp [Placement.borrowed]
    have mapped := entry.mapped _ (List.mem_append_left _ (List.mem_append_right _ region))
    change start.place.data.toNat + start.place.bytes.size ≤ 2 ^ 47 at mapped
    have source := ready.bound
    change start.place.data.toNat ≤ (start.place.data + BitVec.ofNat 64 used).toNat ∧
      (start.place.data + BitVec.ofNat 64 used).toNat + bytes.length ≤ start.place.data.toNat + start.place.bytes.size
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : used < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : start.place.data.toNat + used < 2 ^ 64)]
    omega

  · intro r notInput notOutput notStack
    cases r <;> first | contradiction | rfl

theorem replayReaderSetup {start : Invocation} (entry : Entry start) {s : Cpu}
    {used : Nat} {bytes : List UInt8} (ready : ReaderSetup start s used bytes) :
    ∃ final, Path start.place.code (readerSetupEvents start.place) s final ∧
      ReaderReady start final used bytes := by
  obtain ⟨final, replay, closed, _, _, _⟩ := replayReaderSetupDetailed entry ready
  exact ⟨final, replay, closed⟩

end Snappy.FrameUncompress.X86_64

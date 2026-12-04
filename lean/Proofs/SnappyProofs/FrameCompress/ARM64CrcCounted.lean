import SnappyProofs.FrameCompress.ARM64Counted

namespace Snappy.FrameCompress.ARM64

open Arm64
open Snappy.Crc32c.ARM64
  (Event observed site schedule entryEvents bodyEvents loopEvents returnEvents cursor output descriptor)
open Snappy.UncompressBlock.ARM64 (Access)

set_option maxRecDepth 30000
set_option maxHeartbeats 15000000

abbrev CrcSite := Fin Snappy.Crc32c.ARM64.words.length

def crcAddress (base : Addr) (index : CrcSite) : Addr :=
  base + BitVec.ofNat 64 (4 * index.val)

private def atCrc (base : Addr) (event : Event) : Prop :=
  ∃ index : CrcSite, event.pc = crcAddress base index

macro "crc_position" : tactic => `(tactic |
  first
    | exact ⟨⟨0, by decide⟩, rfl⟩
    | exact ⟨⟨1, by decide⟩, rfl⟩
    | exact ⟨⟨2, by decide⟩, rfl⟩
    | exact ⟨⟨3, by decide⟩, rfl⟩
    | exact ⟨⟨4, by decide⟩, rfl⟩
    | exact ⟨⟨5, by decide⟩, rfl⟩
    | exact ⟨⟨6, by decide⟩, rfl⟩
    | exact ⟨⟨7, by decide⟩, rfl⟩
    | exact ⟨⟨8, by decide⟩, rfl⟩
    | exact ⟨⟨9, by decide⟩, rfl⟩
    | exact ⟨⟨10, by decide⟩, rfl⟩
    | exact ⟨⟨11, by decide⟩, rfl⟩
    | exact ⟨⟨12, by decide⟩, rfl⟩
    | exact ⟨⟨13, by decide⟩, rfl⟩
    | exact ⟨⟨14, by decide⟩, rfl⟩
    | exact ⟨⟨15, by decide⟩, rfl⟩
    | exact ⟨⟨16, by decide⟩, rfl⟩
    | exact ⟨⟨17, by decide⟩, rfl⟩
    | exact ⟨⟨18, by decide⟩, rfl⟩
    | exact ⟨⟨19, by decide⟩, rfl⟩)

private theorem loop_in_crc (base sp start : Addr) (word : BitVec 32) (bytes : List UInt8)
    (event : Event) (member : event ∈ loopEvents base sp start word bytes) : atCrc base event := by
  induction bytes generalizing start word with
  | nil =>
    simp only [loopEvents, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl <;> crc_position
  | cons b bs ih =>
    simp only [loopEvents, bodyEvents, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with ((rfl | rfl) | (rfl | rfl | rfl | rfl | rfl | rfl)) | rest
    all_goals first | crc_position | exact ih _ _ rest

private theorem schedule_in_crc (s : State) (bytes : ByteArray) (event : Event)
    (member : event ∈ schedule s bytes) : atCrc s.pc event := by
  simp only [schedule, entryEvents, returnEvents, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with (rfl | rfl | rfl | rfl) | during | (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
  all_goals first | crc_position | exact loop_in_crc _ _ _ _ _ _ during

private theorem lanes (index : CrcSite) : index.val = 0 ∨ index.val = 1 ∨ index.val = 2 ∨ index.val = 3 ∨
    index.val = 4 ∨ index.val = 5 ∨ index.val = 6 ∨ index.val = 7 ∨ index.val = 8 ∨ index.val = 9 ∨
    index.val = 10 ∨ index.val = 11 ∨ index.val = 12 ∨ index.val = 13 ∨ index.val = 14 ∨ index.val = 15 ∨
    index.val = 16 ∨ index.val = 17 ∨ index.val = 18 ∨ index.val = 19 := by
  have fits : index.val < 20 := index.isLt
  omega

private theorem crc_observation (s : State) (callee : Addr) (index : CrcSite)
    (pc : s.pc = crcAddress callee index) :
    Checksum.trace [observed callee s] = instructionAccess s (Snappy.Crc32c.ARM64.instructions[index.val]!) := by
  have values := lanes index
  obtain ⟨i, hi⟩ := index
  rcases values with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [Checksum.trace, observed, pc, crcAddress, instructionAccess, Snappy.UncompressBlock.ARM64.instructionAccess,
      Snappy.Crc32c.ARM64.instructions, evalAddrMode, extendVal, MemWidth.bytes, BitVec.add_right_inj, show (RegWidth.W64 == RegWidth.W32) = false from rfl]

private theorem crc_register (base : Addr) (s : State) (index : CrcSite) :
    ((program base).evalInst (Snappy.Crc32c.ARM64.instructions[index.val]!) s).readReg64 .x1 =
      s.readReg64 .x1 := by
  have values := lanes index
  obtain ⟨i, hi⟩ := index
  rcases values with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [Snappy.Crc32c.ARM64.instructions, Program.evalInst, execInstWithSvc, evalAddrMode,
      State.readReg64, State.writeReg64, State.writeReg, RegFile.read, RegFile.write] <;>
    first | rfl | (split <;> first | rfl | (split <;> rfl))

set_option linter.unusedSimpArgs false in
private theorem crc_memory (base : Addr) (s : State) (index : CrcSite) :
    ((program base).evalInst (Snappy.Crc32c.ARM64.instructions[index.val]!) s).mem = s.mem ∨
    ((program base).evalInst (Snappy.Crc32c.ARM64.instructions[index.val]!) s).mem =
      s.mem.write64 (output s) (s.readReg64 .x5) := by
  by_cases store : index.val = 17
  · rw [store]
    rw [show Snappy.Crc32c.ARM64.instructions[17]! =
      .str .X64 .x5 (.Offset .x1 0) from rfl]
    simp only [Program.evalInst, execInstWithSvc, execStr, evalAddrMode, AddrMode.baseReg,
      checkAddrSPAligned, checkRegSPAligned, MemWidth.bytes, State.setMem, State.advancePC, output,
      Memory.writeSized, State.readReg64, RegFile.read]
    simp only [Bool.not_true, Bool.false_eq_true, ite_false,
      show (1#5 == 31#5) = false from rfl, show (5#5 == 31#5) = false from rfl, BitVec.add_zero]
    cases available : s.mem.canWrite (s.regs.regs 1#5) 8 <;> simp [available, State.setStatus]
  · left
    have allowed : boundedOp (Snappy.Crc32c.ARM64.instructions[index.val]!) = true := by
      have values := lanes index
      obtain ⟨i, hi⟩ := index
      rcases values with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    have effects := bounded_effects base s _ allowed
    have cells : ((program base).evalInst (Snappy.Crc32c.ARM64.instructions[index.val]!) s).mem.cells =
        s.mem.cells := by
      funext a
      apply effects.outside
      rintro ⟨event, member, kind, _⟩
      have values := lanes index
      obtain ⟨i, hi⟩ := index
      rcases values with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [Snappy.Crc32c.ARM64.instructions, instructionAccess,
          Snappy.UncompressBlock.ARM64.instructionAccess] at member <;>
        first
        | contradiction
        | rw [member] at kind; contradiction
        | rcases member with one | two
          · rw [one] at kind; contradiction
          · first
            | rw [two] at kind; contradiction
            | rcases two with two | three
              · rw [two] at kind; contradiction
              · rw [three] at kind; contradiction
    exact Memory.ext cells

private theorem crc_preserves_image (base callee : Addr) (s : State) (index : CrcSite)
    (image : Snappy.Crc32c.ARM64.ImageLoaded callee s.mem)
    (separate : Snappy.Crc32c.ARM64.CodeOutputDisjoint callee (output s))
    (table : Snappy.Crc32c.ARM64.TableOutputDisjoint callee (output s)) :
    Snappy.Crc32c.ARM64.ImageLoaded callee
      ((program base).evalInst (Snappy.Crc32c.ARM64.instructions[index.val]!) s).mem := by
  rcases crc_memory base s index with original | store
  · rw [original]
    exact image
  · rw [store]
    exact Snappy.Crc32c.ARM64.image_after_store image separate table

private theorem crc_live_step {callee : Addr} {s t : State}
    (step : Step (Snappy.Crc32c.ARM64.program callee) s t) : s.status = .Running := by
  cases step <;> assumption

private theorem crc_step_deterministic {callee : Addr} {s t u : State}
    (a : Step (Snappy.Crc32c.ARM64.program callee) s t)
    (b : Step (Snappy.Crc32c.ARM64.program callee) s u) : t = u := by
  cases a <;> cases b <;>
    simp_all [show ∀ address, (Snappy.Crc32c.ARM64.program callee).externAt? address = none from fun _ => rfl]

private theorem crc_retired {base callee : Addr} {s t : State} {index : CrcSite}
    (pc : s.pc = crcAddress callee index)
    (image : Snappy.Crc32c.ARM64.ImageLoaded callee s.mem)
    (step : Step (Snappy.Crc32c.ARM64.program callee) s t) :
    Retired base s t (Checksum.trace [observed callee s]) ∧
      (program base).evalInst (Snappy.Crc32c.ARM64.instructions[index.val]!) s = t ∧
      (∀ op, (program base).fetchMem s.mem s.pc = some op → boundedOp op = true) := by
  have reference := Snappy.Crc32c.ARM64.stepAt image (crc_live_step step) pc
  have same := crc_step_deterministic reference step
  have exactWord := Snappy.Crc32c.ARM64.decodedAt index
  obtain ⟨aligned, executable, bytes⟩ := image.code index
  have fetched : (program base).fetchMem s.mem s.pc =
      some (Snappy.Crc32c.ARM64.instructions[index.val]!) := by
    rw [pc]
    change (if (crcAddress callee index).toNat % 4 ≠ 0 then none
      else if !(s.mem.canExec (crcAddress callee index) 4) then none
      else decode (s.mem.read32 (crcAddress callee index))) = _
    unfold crcAddress
    rw [ite_eq_right (not_not_intro aligned)]
    simpa only [executable, Bool.not_true, Bool.false_eq_true, ite_false, bytes] using exactWord
  refine ⟨⟨_, crc_live_step step, fetched, same, crc_observation s callee index pc⟩, same, ?_⟩
  intro op word
  cases Option.some.inj (word.symm.trans fetched)
  have all : ∀ i : CrcSite, boundedOp (Snappy.Crc32c.ARM64.instructions[i.val]!) = true := by
    decide +kernel
  exact all index

private theorem crc_run_counted {base callee : Addr} {inside : Addr → Prop} {s t : State} {events : List Event}
    (code : ∀ i : CrcSite, inside (crcAddress callee i))
    (path : Snappy.Crc32c.ARM64.Run callee events s t)
    (image : Snappy.Crc32c.ARM64.ImageLoaded callee s.mem)
    (apart : Snappy.Crc32c.ARM64.CodeOutputDisjoint callee (output s))
    (table : Snappy.Crc32c.ARM64.TableOutputDisjoint callee (output s))
    (seen : ∀ event ∈ events, atCrc callee event) :
    Counted base inside s t events.length (Checksum.trace events) := by
  induction path with
  | @last before finish _ step =>
    obtain ⟨index, pc⟩ := seen (observed callee before) List.mem_cons_self
    change before.pc = crcAddress callee index at pc
    obtain ⟨retired, _, allowed⟩ := crc_retired pc image step
    simpa only [List.length_cons, List.length_nil, List.append_nil] using
      Counted.more (show inside before.pc from pc ▸ code index) retired allowed Counted.done
  | @next before mid finish tail _ step _ ih =>
    obtain ⟨index, pc⟩ := seen (observed callee before) List.mem_cons_self
    change before.pc = crcAddress callee index at pc
    obtain ⟨retired, running, allowed⟩ := crc_retired pc image step
    have after : Snappy.Crc32c.ARM64.ImageLoaded callee mid.mem := by
      rw [← running]
      exact crc_preserves_image base callee before index image apart table
    have readOnly : output mid = output before := by
      rw [← running]
      exact crc_register base before index
    have next := ih after (by rwa [readOnly]) (by rwa [readOnly])
      (fun event h => seen event (List.mem_cons_of_mem _ h))
    simpa only [Checksum.trace, List.length_cons, List.append_nil, List.append_assoc] using
      Counted.more (show inside before.pc from pc ▸ code index) retired allowed next

theorem crc_counted {base : Addr} {inside : Addr → Prop} {s t : State} {bytes : ByteArray} {events : List Event}
    (code : ∀ i : CrcSite, inside (crcAddress s.pc i))
    (entry : Snappy.Crc32c.ARM64.CallInput s bytes)
    (result : Snappy.Crc32c.ARM64.CallResult s t bytes events) :
    Counted base inside s t events.length (Checksum.trace events) :=
  crc_run_counted code result.ran entry.loaded entry.outsideCode entry.outsideTable
    (fun event member => schedule_in_crc s bytes event (result.schedule ▸ member))

end Snappy.FrameCompress.ARM64

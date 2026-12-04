import SnappyProofs.CompressBlock.ARM64ControlFlow
import SnappyProofs.CompressBlock.ARM64Effects

namespace Snappy.CompressBlock.ARM64

open Arm64

def outputWriteSize : Instr → Nat
  | .str width _ (.PostIndex dest _) => if dest = .x5 then width.bytes else 0
  | _ => 0

private def leavesOutput (op : Instr) : Bool :=
  permittedFor (fun i => decide (i ≠ 5)) op

private def outputCursorRule (op : Instr) : Bool :=
  match op with
  | .str width _ (.PostIndex dest inc) =>
    if dest = .x5 then decide (inc = BitVec.ofNat 64 width.bytes) else leavesOutput op
  | _ => leavesOutput op

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
private theorem output_sites_checked : ∀ i : Fin Image.arm64Words.length,
    (if i.val = 1 then true else (decode Image.arm64Words[i]).any outputCursorRule) = true := by
  decide +kernel

private theorem output_static {s t : State} {base : Addr} {op : Instr}
    (retired : Retirement base op s t) (allowed : leavesOutput op = true) :
    t.readReg64 .x5 = s.readReg64 .x5 := by
  have frame := permitted_abi base s op allowed
  rw [← retired.evaluated]
  exact frame.registers 5 (by decide)

private theorem output_store_step {s t : State} {base : Addr} {size : MemWidth} {r : Reg} {inc : Addr}
    (retired : Retirement base (.str size r (.PostIndex .x5 inc)) s t) :
    t.readReg64 .x5 = s.readReg64 .x5 + inc := by
  have live := retired.afterRunning
  rw [← retired.evaluated] at live ⊢
  have eval : (program base).evalInst (.str size r (.PostIndex .x5 inc)) s =
      if !s.mem.canWrite (s.readReg64 .x5) size.bytes then
        s.setStatus (.Exception "permission fault")
      else ((s.setMem (s.mem.writeSized size (s.readReg64 .x5) (s.readReg64 r))).writeReg64
        .x5 (s.readReg64 .x5 + inc)).advancePC := rfl
  rw [eval] at live ⊢
  by_cases permission : s.mem.canWrite (s.readReg64 .x5) size.bytes = true
  · rw [permission]
    rfl
  · have denied : s.mem.canWrite (s.readReg64 .x5) size.bytes = false := by
      cases bit : s.mem.canWrite (s.readReg64 .x5) size.bytes <;> simp_all
    rw [denied] at live
    cases live

/-- Every successful linked instruction after the initial cursor load
advances the output pointer by exactly the size of its output write,
or leaves the pointer fixed. -/
theorem Retirement.outputCursor {base : Addr} {s t : State} {op : Instr}
    (retired : Retirement base op s t) (pastLoad : retired.index.val ≠ 1) :
    t.readReg64 .x5 = s.readReg64 .x5 + BitVec.ofNat 64 (outputWriteSize op) := by
  have permitted := output_sites_checked retired.index
  rw [ite_eq_right pastLoad, retired.opcode] at permitted
  change outputCursorRule op = true at permitted
  cases op <;> try exact (output_static retired permitted).trans (BitVec.add_zero _).symm
  case str width r mode =>
    cases mode <;> try exact (output_static retired permitted).trans (BitVec.add_zero _).symm
    case PostIndex dest inc =>
      by_cases output : dest = .x5
      · subst dest
        simp only [outputCursorRule, ite_true] at permitted
        simp only [outputWriteSize, ite_true]
        rw [← of_decide_eq_true permitted]
        exact output_store_step retired
      · simp only [outputCursorRule, output, ite_false] at permitted
        simp only [outputWriteSize, output, ite_false, BitVec.add_zero]
        exact output_static retired permitted

theorem output_write_observed {op : Instr} {s : State} (nonempty : 0 < outputWriteSize op) :
    dataAccess s op = [.write (s.readReg64 .x5) (outputWriteSize op)] := by
  cases op <;> try contradiction
  case str width r mode =>
    cases mode <;> try contradiction
    case PostIndex dest inc =>
      by_cases selected : dest = .x5
      · subst dest
        simp [dataAccess, outputWriteSize, evalAddrMode]
      · simp [outputWriteSize, selected] at nonempty

/-- Output-write events named by the decoded operation that caused
them, with all other architectural observations erased. -/
def outputWrites (before : State) (op : Instr) : List Access :=
  let width := outputWriteSize op
  if width = 0 then [] else [.write (before.readReg64 .x5) width]

theorem outputWrites_mem {s : State} {op : Instr} {event : Access}
    (writes : event ∈ outputWrites s op) : event ∈ dataAccess s op := by
  by_cases zero : outputWriteSize op = 0
  · simp [outputWrites, zero] at writes
  · rw [output_write_observed (by omega)]
    simpa only [outputWrites, zero, ite_false] using writes

/-- A returned invocation with its exact subset of output-write
observations retained. -/
inductive ActualOutput (base : Addr) : State → State → Nat → List Access → List Access → Prop where
  | returned {s t : State} (last : Retirement base (.ret .lr) s t) :
      ActualOutput base s t 1 (observation s t (.ret .lr)) []
  | executed {s middle t : State} {op : Instr} {count : Nat} {trace writes : List Access}
      (first : Retirement base op s middle) (returns : ∀ r, op ≠ .ret r)
      (rest : ActualOutput base middle t count trace writes) :
      ActualOutput base s t (count + 1) (observation s middle op ++ trace) (outputWrites s op ++ writes)

theorem Invocation.outputWrites {base : Addr} {s t : State} {count : Nat} {trace : List Access}
    (run : Invocation base s t count trace) : ∃ writes, ActualOutput base s t count trace writes := by
  induction run with
  | returned last => exact ⟨[], .returned last⟩
  | executed first returns _ ih =>
    obtain ⟨writes, continuation⟩ := ih
    exact ⟨_, .executed first returns continuation⟩

/-- An output-width increment belongs to the exact linked image and
cannot push the cursor by more than one machine word per instruction. -/
private theorem writeSize_max (op : Instr) : outputWriteSize op ≤ 8 := by
  cases op <;> try exact (show 0 ≤ 8 by decide)
  case str width r mode =>
    cases mode <;> try exact (show 0 ≤ 8 by decide)
    case PostIndex dest inc =>
      by_cases output : dest = .x5
      · simp only [outputWriteSize, output, ite_true]
        cases width <;> decide
      · simp [outputWriteSize, output]

def ContainsOutput (start : Addr) (len : Nat) (writes : List Access) : Prop :=
  ∀ event ∈ writes, ∃ offset width, offset + width ≤ len ∧
    event = .write (start + BitVec.ofNat 64 offset) width

def CoversOutput (start : Addr) (len : Nat) (writes : List Access) : Prop :=
  ∀ i < len, ∃ event ∈ writes, event.Writes (start + BitVec.ofNat 64 i)

/-- Once the descriptor loads have completed, every actual output
write is in the consecutive extent delimited by the final cursor. -/
theorem ActualOutput.contiguous {base : Addr} {s t : State} {count : Nat} {trace writes : List Access}
    (run : ActualOutput base s t count trace writes)
    (afterPrologue : ∀ i : Fin Image.arm64Words.length, s.pc = base + BitVec.ofNat 64 (4 * i.val) → 2 ≤ i.val) :
    ∃ bytes, bytes ≤ 8 * count ∧ t.readReg64 .x5 = s.readReg64 .x5 + BitVec.ofNat 64 bytes ∧
      ContainsOutput (s.readReg64 .x5) bytes writes ∧ CoversOutput (s.readReg64 .x5) bytes writes := by
  induction run with
  | returned last =>
    have cursor := last.outputCursor (by have later := afterPrologue last.index last.pc; omega)
    exact ⟨0, by decide, cursor, by simp [ContainsOutput], by simp [CoversOutput]⟩
  | @executed before middle final op count trace writes first nonret _ ih =>
    obtain ⟨next, selected, nextPC⟩ := first.nextFiniteSite nonret
    have later := afterPrologue first.index first.pc
    have later' : 2 ≤ next.val := by
      have rule := after_prologue_edges first.index
      rw [ite_eq_right (Nat.not_lt_of_ge later), first.opcode] at rule
      change (successors first.index.val op).all (fun j => decide (2 ≤ j)) = true at rule
      rw [List.all_eq_true] at rule
      exact of_decide_eq_true (rule next.val selected)
    have entry : ∀ i : Fin Image.arm64Words.length,
        middle.pc = base + BitVec.ofNat 64 (4 * i.val) → 2 ≤ i.val := by
      intro i pc
      rw [linked_site_unique base i next (pc.symm.trans nextPC)]
      exact later'
    obtain ⟨tailSize, tailFits, tailCursor, tailOutput, tailCover⟩ := ih entry
    have chunk := writeSize_max op
    have initialCursor := first.outputCursor (by omega)
    refine ⟨outputWriteSize op + tailSize, by omega, ?_, ?_, ?_⟩
    · rw [tailCursor, initialCursor, BitVec.add_assoc, BitVec.ofNat_add_ofNat]
    · intro event written
      rcases List.mem_append.mp written with eventHead | eventTail
      · by_cases zero : outputWriteSize op = 0
        · simp [outputWrites, zero] at eventHead
        · simp only [outputWrites, zero, ite_false] at eventHead
          have eq := List.mem_singleton.mp eventHead
          exact ⟨0, outputWriteSize op, by omega, by simpa only [BitVec.ofNat_eq_ofNat, BitVec.add_zero] using eq⟩
      · obtain ⟨i, size, tight, eq⟩ := tailOutput event eventTail
        refine ⟨outputWriteSize op + i, size, by omega, ?_⟩
        rw [eq, initialCursor, BitVec.add_assoc, BitVec.ofNat_add_ofNat]
    · intro i inside
      by_cases beforeTail : i < outputWriteSize op
      · have nonzero : outputWriteSize op ≠ 0 := by omega
        let e := Access.write (before.readReg64 .x5) (outputWriteSize op)
        refine ⟨e, List.mem_append_left _ ?_, ⟨i, beforeTail, rfl⟩⟩
        simp [e, outputWrites, nonzero]
      · obtain ⟨event, tailHas, writesAt⟩ := tailCover (i - outputWriteSize op) (by omega)
        have addr : middle.readReg64 .x5 + BitVec.ofNat 64 (i - outputWriteSize op) =
            before.readReg64 .x5 + BitVec.ofNat 64 i := by
          rw [initialCursor, BitVec.add_assoc, BitVec.ofNat_add_ofNat, show
            outputWriteSize op + (i - outputWriteSize op) = i by omega]
        exact ⟨event, List.mem_append_right _ tailHas, addr ▸ writesAt⟩

theorem ActualOutput.in_trace {base : Addr} {s t : State} {count : Nat} {trace writes : List Access}
    (actual : ActualOutput base s t count trace writes) {event : Access} (seen : event ∈ writes) :
    event ∈ trace := by
  induction actual with
  | returned _ => contradiction
  | executed first notReturn rest ih =>
    rcases List.mem_append.mp seen with firstWrites | suffix
    · apply List.mem_append_left
      exact List.mem_cons_of_mem _ (List.mem_append_left _ (outputWrites_mem firstWrites))
    · exact List.mem_append_right _ (ih suffix)

end Snappy.CompressBlock.ARM64

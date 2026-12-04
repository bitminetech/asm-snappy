import SnappyProofs.CompressBlock.RISCV64ScanPlan
import SnappyProofs.CompressBlock.RISCV64ProbeAdvance
import SnappyProofs.CompressBlock.RISCV64ProbeBody

noncomputable section

namespace Snappy.CompressBlock.RISCV64

open SnappyProofs.RISCV64Scalar
open Snappy.Compress.RISCV64.Encoder
open Snappy.ReadLength.RISCV64 (Event)
open Snappy.UncompressBlock.RISCV64 (Covers OwnsEvents)

set_option maxRecDepth 65536
set_option maxHeartbeats 16000000

structure SearchFixed (start : Call) (c : Cursor start) (level : Nat) : Prop where
  source : c.cpu.reg 9 = start.source
  table : c.cpu.reg 19 = start.scratch
  shift : c.cpu.reg 22 = BitVec.ofNat 64 (tableShift level)
  guard : c.cpu.reg 23 = BitVec.ofNat 64 (start.input.length - 15)
  multiplier : c.cpu.reg 27 = 0x1e35a7bd#64

structure SearchReady (start : Call) (c : Cursor start) (level position skip index : Nat) : Prop where
  pc : c.cpu.pc = start.code + 150#64
  fixed : SearchFixed start c level
  positionReg : c.cpu.reg 14 = BitVec.ofNat 64 position
  skipReg : c.cpu.reg 13 = BitVec.ofNat 64 skip
  indexReg : c.cpu.reg 26 = BitVec.ofNat 64 index
  indexBound : index < tableCapacity level
  inside : position ≤ start.input.length
  schedule : SearchCursor position skip
  table : ValidTable start c.memory level position

def SearchKeeps (r : Reg) : Prop :=
  r ≠ 5 ∧ r ≠ 6 ∧ r ≠ 7 ∧ r ≠ 13 ∧ r ≠ 14 ∧ r ≠ 15 ∧ r ≠ 25 ∧ r ≠ 26 ∧ r ≠ 28

structure SearchHit (start : Call) (c : Cursor start) (level first position candidate : Nat) : Prop where
  pc : c.cpu.pc = start.code + 306#64
  atLeast : first ≤ position
  candidateEarlier : candidate < position
  within : position + 4 ≤ start.input.length
  positionReg : c.cpu.reg 25 = BitVec.ofNat 64 position
  candidateReg : c.cpu.reg 15 = BitVec.ofNat 64 candidate
  equalWord : wordAt start position = wordAt start candidate
  table : ValidTable start c.memory level (position + 1)

structure SearchResult (start : Call) (before after : Cursor start) (level first skip index : Nat)
    (past trace : List Event) : Prop where
  ran : Path image start.code trace before.machine after.machine
  count : trace.length ≤ 5 + 45 * (start.input.length - first)
  preserved : ∀ r, SearchKeeps r → after.cpu.reg r = before.cpu.reg r
  memoryOutside : ∀ address, ¬start.scratchRegion.contains address 1 →
    after.memory.cells address = before.memory.cells address
  owns : OwnsEvents (fun address => Borrowed start address 1) past trace
  result : after.cpu.pc = start.code + 812#64 ∨ ∃ position candidate, SearchHit start after level first position candidate
  planned : ∃ outcome, ScanPlan start level first skip index before.memory after.memory outcome trace ∧
    match outcome with
    | none => after.cpu.pc = start.code + 812#64
    | some (position, candidate) => SearchHit start after level first position candidate

private theorem invariantsAfterAdvance {start : Call} {before after : Cursor start}
    {level position skip : Nat} {trace : List Event} (inv : SearchFixed start before level)
    (advanced : ProbeAdvanced start before after position skip trace) : SearchFixed start after level :=
  ⟨(advanced.preserved 9 (by unfold AdvanceUntouched; decide)).trans inv.source,
   (advanced.preserved 19 (by unfold AdvanceUntouched; decide)).trans inv.table,
   (advanced.preserved 22 (by unfold AdvanceUntouched; decide)).trans inv.shift,
   (advanced.preserved 23 (by unfold AdvanceUntouched; decide)).trans inv.guard,
   (advanced.preserved 27 (by unfold AdvanceUntouched; decide)).trans inv.multiplier⟩

private theorem invariantsAfterBody {start : Call} {before after : Cursor start}
    {level position next candidate index : Nat} (inv : SearchFixed start before level)
    (body : ProbeBody start before after level position next candidate index) : SearchFixed start after level :=
  ⟨(body.kept 9 (by unfold ProbeBodyKeeps; decide)).trans inv.source,
   (body.kept 19 (by unfold ProbeBodyKeeps; decide)).trans inv.table,
   (body.kept 22 (by unfold ProbeBodyKeeps; decide)).trans inv.shift,
   (body.kept 23 (by unfold ProbeBodyKeeps; decide)).trans inv.guard,
   (body.kept 27 (by unfold ProbeBodyKeeps; decide)).trans inv.multiplier⟩

private theorem probeLength (start : Call) (position next candidate index : Nat) :
    (probeBodyTrace start position next candidate index).length = 40 := rfl

/-- Replay the skip loop until the first matching word or the suffix.
The induction follows actual retirements and keeps every table read
inside the active table's chronological initialization coverage. -/
theorem searchToHitOrEnd {start : Call} (entry : Entry image start)
    {level : Nat} (levelBound : level ≤ 6) (large : 17 ≤ start.input.length)
    (position skip index : Nat) (c : Cursor start) (ready : SearchReady start c level position skip index)
    (past : List Event) (initialized : ∀ i < 2 * tableCapacity level, Covers past (start.scratch + BitVec.ofNat 64 i)) :
    ∃ after : Cursor start, ∃ trace, SearchResult start c after level position skip index past trace := by
  generalize measure : start.input.length - position = fuel
  induction fuel using Nat.strongRecOn generalizing position skip index c past with
  | _ remaining ih =>
    obtain ⟨advanced, moved⟩ := advanceProbe entry c position skip ready.schedule ready.inside ready.pc
      ready.positionReg ready.skipReg ready.fixed.guard
    have held (r : Reg) (keeps : SearchKeeps r) : advanced.cpu.reg r = c.cpu.reg r := by
      obtain ⟨_, _, p7, p13, p14, _, p25, _, _⟩ := keeps
      exact moved.preserved r ⟨p7, p13, p14, p25⟩
    let next := position + skip / 32
    have nextLater : position < next := ready.schedule.progress
    by_cases finished : start.input.length - 15 < next
    · have finalPC : advanced.cpu.pc = start.code + 812#64 := by
        simpa [next, show start.input.length - 15 < position + skip / 32 from finished] using moved.pc
      have plan : ScanPlan start level position skip index c.memory advanced.memory none (advanceTrace start.code) := by
        rw [moved.memory]
        exact .stopped finished
      refine ⟨advanced, advanceTrace start.code, ⟨moved.ran, ?_, held,
        by intro address _; rw [moved.memory], ownsAdvance start past, .inl finalPC, ⟨none, plan, finalPC⟩⟩⟩
      rw [moved.steps]
      omega
    · have nextInside : next ≤ start.input.length - 15 := by omega
      have afterPC : advanced.cpu.pc = start.code + 166#64 := by
        simpa [next, show ¬start.input.length - 15 < position + skip / 32 from finished] using moved.pc
      have fixed := invariantsAfterAdvance ready.fixed moved
      have table : ValidTable start advanced.memory level position := by rw [moved.memory]; exact ready.table
      have indexOff : advanced.cpu.reg 26 = BitVec.ofNat 64 index :=
        (moved.preserved 26 (by unfold AdvanceUntouched; decide)).trans ready.indexReg
      obtain ⟨tested, candidate, body⟩ := executeProbeBody entry advanced levelBound ready.indexBound nextLater nextInside large
        table afterPC fixed.source moved.current moved.next indexOff fixed.table fixed.multiplier fixed.shift
      let prefixTrace := scanIterationTrace start position next candidate index
      have update : tested.memory = updateSlot start c.memory index position := by
        rw [body.memory, moved.memory]
        rfl
      have readCandidate : candidate = (c.memory.read16 (tableSlot start index)).toNat := by
        simpa only [moved.memory] using body.candidateValue
      have ran : Path image start.code prefixTrace c.machine tested.machine := Path.append moved.ran body.ran
      have owns : OwnsEvents (fun address => Borrowed start address 1) past prefixTrace :=
        (ownsAdvance start past).append (body.owns _ (fun i hi => (initialized i hi).extend))
      have prefixLength : prefixTrace.length = 45 := by
        simp only [prefixTrace, scanIterationTrace, List.length_append, moved.steps, probeLength]
      have untouched (address : Addr) (outside : ¬start.scratchRegion.contains address 1) :
          tested.memory.cells address = c.memory.cells address := by
        have cap := (tableCapacity_bounds levelBound).2
        have indexBound := ready.indexBound
        rw [body.memory, moved.memory]
        exact table_store_frame entry _ (by omega) _ _ outside
      have keep (r : Reg) (select : SearchKeeps r) : tested.cpu.reg r = c.cpu.reg r := by
        obtain ⟨p5, p6, p7, p13, p14, p15, p25, p26, p28⟩ := select
        exact (body.kept r ⟨p5, p6, p7, p15, p26, p28⟩).trans (moved.preserved r ⟨p7, p13, p14, p25⟩)
      by_cases found : wordAt start position = wordAt start candidate
      · have hit : SearchHit start tested level position position candidate :=
          ⟨by simpa [found] using body.pc, Nat.le_refl _, body.candidateEarlier, by omega,
            (body.kept 25 (by unfold ProbeBodyKeeps; decide)).trans moved.current,
            body.candidateRegister, found, body.invariant⟩
        have plan : ScanPlan start level position skip index c.memory tested.memory (some (position, candidate)) prefixTrace := by
          rw [update]
          exact .hit ready.indexBound nextLater nextInside body.candidateEarlier readCandidate found
        refine ⟨tested, prefixTrace, ⟨ran, ?_, keep, untouched, owns, .inr ⟨position, candidate, hit⟩,
          ⟨some (position, candidate), plan, hit⟩⟩⟩
        rw [prefixLength]
        omega
      · let newIndex := (hashValue (wordAt start next) level).toNat
        have nextReady : SearchReady start tested level next (skip + skip / 32) newIndex := by
          refine ⟨by simpa [found] using body.pc, invariantsAfterBody fixed body, ?_, ?_, ?_,
            hashFits _ levelBound, by omega, ready.schedule.step, ?_⟩
          · exact (body.kept 14 (by unfold ProbeBodyKeeps; decide)).trans moved.next
          · exact (body.kept 13 (by unfold ProbeBodyKeeps; decide)).trans moved.increased
          · rw [body.hash]
            simp [newIndex]
          · intro j hj
            exact Nat.lt_of_lt_of_le (body.invariant j hj) (by omega)
        have decrease : start.input.length - next < remaining := by omega
        obtain ⟨after, rest, search⟩ := ih _ decrease next (skip + skip / 32) newIndex tested nextReady
          (past ++ prefixTrace) (fun i hi => (initialized i hi).extend) rfl
        refine ⟨after, prefixTrace ++ rest, ⟨Path.append ran search.ran, ?_,
          fun r hr => (search.preserved r hr).trans (keep r hr),
          fun address outside => (search.memoryOutside address outside).trans (untouched address outside),
          owns.append search.owns, ?_, ?_⟩⟩
        · have cost := search.count
          rw [List.length_append, prefixLength]
          omega
        · rcases search.result with finished | ⟨p, d, hit⟩
          · exact .inl finished
          · exact .inr ⟨p, d, { hit with atLeast := Nat.le_trans (Nat.le_of_lt nextLater) hit.atLeast }⟩

        · obtain ⟨result, tail, resultReady⟩ := search.planned
          rw [update] at tail
          refine ⟨result, .miss ready.indexBound nextLater nextInside body.candidateEarlier readCandidate found tail, ?_⟩
          cases result with
          | none => exact resultReady
          | some selected =>
            exact { resultReady with atLeast := Nat.le_trans (Nat.le_of_lt nextLater) resultReady.atLeast }

end Snappy.CompressBlock.RISCV64

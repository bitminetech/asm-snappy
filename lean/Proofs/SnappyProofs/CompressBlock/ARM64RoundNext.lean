import SnappyProofs.CompressBlock.ARM64AfterCopy
import SnappyProofs.CompressBlock.ARM64ResumeSearch
import SnappyProofs.CompressBlock.ARM64SpanFrame

namespace Snappy.CompressBlock.ARM64

open Arm64

/-- The next encoder edge is either the terminal literal check or a
confirmed match whose candidate is strictly before its source cursor. -/
def SearchEdge (base : Addr) (s : State) (slots : Nat) : Prop :=
  s.pc = base + 552#64 ∨
    ((s.pc = base + 172#64 ∧ (s.readReg64 .x9).toNat < (s.readReg64 .x10).toNat) ∨
     (s.pc = base + 288#64 ∧ s.readReg64 .x9 = s.readReg64 .x10)) ∧
    PriorTable s.mem (s.readReg64 .x1) slots ((s.readReg64 .x10).toNat + 1) ∧
    (s.readReg64 .x15).toNat < (s.readReg64 .x10).toNat ∧
    (s.readReg64 .x10).toNat + 4 ≤ (s.readReg64 .x4).toNat ∧
    s.mem.read32 (s.readReg64 .x3 + s.readReg64 .x10) =
      s.mem.read32 (s.readReg64 .x3 + s.readReg64 .x15)

private theorem same_shift {s t : State} (frame : ProbeFrame s t) :
    t.readReg32 .x6 = s.readReg32 .x6 := by
  change (t.readReg64 .x6).truncate 32 = (s.readReg64 .x6).truncate 32
  rw [frame.shift]

private theorem same_mul {s t : State} (frame : ProbeFrame s t) :
    t.readReg32 .x12 = s.readReg32 .x12 := by
  change (t.readReg64 .x12).truncate 32 = (s.readReg64 .x12).truncate 32
  rw [frame.multiplier]

/-- After a copy, advance the covered prefix and reach the actual next
match or tail edge. Until that edge the machine modifies only table slots. -/
theorem advance_round {base : Addr} {s : State} {level : Nat}
    (loaded : HasImage base s.mem) (running : s.status = .Running) (pc : s.pc = base + 464#64)
    (levelFit : level ≤ 6) (shift : (s.readReg32 .x6).toNat = tableShift level)
    (multiplier : s.readReg32 .x12 = hashMultiplier)
    (positive : 0 < (s.readReg64 .x10).toNat)
    (bounded : (s.readReg64 .x4).toNat ≤ 65536)
    (margin : (s.readReg64 .x8).toNat = (s.readReg64 .x4).toNat - 15)
    (readable : ∀ offset width, offset + width ≤ (s.readReg64 .x4).toNat →
      s.mem.canRead (s.readReg64 .x3 + BitVec.ofNat 64 offset) width = true)
    (layout : ProbeLayout base s.mem (s.readReg64 .x3) (s.readReg64 .x1)
      (s.readReg64 .x4).toNat (tableCapacity level))
    (table : PriorTable s.mem (s.readReg64 .x1) (tableCapacity level) (s.readReg64 .x10).toNat) :
    ∃ done, Within base s done (30 + 15 * (s.readReg64 .x4).toNat) ∧ done.status = .Running ∧
      ProbeFrame (s.writeReg64 .x9 (s.readReg64 .x10)) done ∧ HasImage base done.mem ∧
      ProbeLayout base done.mem (s.readReg64 .x3) (s.readReg64 .x1)
        (s.readReg64 .x4).toNat (tableCapacity level) ∧
      OutsideTableFrame (tableCapacity level) (s.readReg64 .x1) s.mem done.mem ∧
      SearchEdge base done (tableCapacity level) := by
  obtain ⟨next, advance, mem, live, covered, active, limit, context, decision⟩ :=
    after_copy_check loaded running pc
  have source : next.readReg64 .x3 = s.readReg64 .x3 := context.source
  have size : next.readReg64 .x4 = s.readReg64 .x4 := context.length
  have scratch : next.readReg64 .x1 = s.readReg64 .x1 := context.scratch
  have image : HasImage base next.mem := by rwa [mem]
  by_cases tail : (s.readReg64 .x8).toNat ≤ (s.readReg64 .x10).toNat
  · rw [ite_eq_left tail] at decision
    refine ⟨next, advance.within.weaken (by omega), live, context, image, ?_, ?_, Or.inl decision⟩
    · rwa [mem]
    · intro atAddr _
      rw [mem]
  · rw [ite_eq_right tail] at decision
    have validCurrent : 0 < (next.readReg64 .x10).toNat := by rwa [active]
    have windowFits : (next.readReg64 .x10).toNat - 1 + 8 ≤ (s.readReg64 .x4).toNat := by
      rw [active]
      omega
    have nonzero : (next.readReg64 .x10 - 1).toNat = (next.readReg64 .x10).toNat - 1 :=
      BitVec.toNat_sub_of_le (by change 1 ≤ (next.readReg64 .x10).toNat; omega)
    have windowRead : next.mem.canRead (resumeWindow next) 8 = true := by
      rw [resumeWindow, mem, source]
      have grant := readable ((next.readReg64 .x10).toNat - 1) 8 windowFits
      rw [← nonzero] at grant
      simpa only [BitVec.ofNat_toNat, BitVec.setWidth_eq] using grant
    have ⟨done, nextSteps, nextLive, frame, kept, work, isolated, branch⟩ :=
      restart_search image live decision levelFit (by rwa [same_shift context])
        (by rwa [same_mul context]) validCurrent (covered.trans active.symm) (by rwa [size])
        (by rwa [limit, size]) (by rw [active, limit]; omega) windowRead
        (by rwa [mem, source, scratch, size]) (by rwa [mem, scratch, active])
    rw [source, scratch, size] at work
    rw [scratch, mem] at isolated
    have counted := advance.within.append nextSteps
    rw [size] at counted
    refine ⟨done, counted.weaken (by omega), nextLive, context.trans frame, kept, work, isolated, ?_⟩
    rcases branch with tailPC | ⟨hit, tab, before, fits, same⟩
    · exact Or.inl tailPC
    · rw [← frame.emitStart] at hit
      rw [← frame.scratch] at tab
      rw [← frame.length] at fits
      rw [← frame.source] at same
      exact Or.inr ⟨hit, tab, before, fits, same⟩

end Snappy.CompressBlock.ARM64

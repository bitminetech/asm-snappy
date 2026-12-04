import SnappyProofs.CompressBlock.RISCV64ResumePlan
import SnappyProofs.CompressBlock.RISCV64RefreshPrior
import SnappyProofs.CompressBlock.RISCV64RefreshActive
import SnappyProofs.CompressBlock.RISCV64RefreshRetry

noncomputable section

namespace Snappy.CompressBlock.RISCV64

open SnappyProofs.RISCV64Scalar
open Snappy.Compress.RISCV64.Encoder
open Snappy.ReadLength.RISCV64 (Event)
open Snappy.UncompressBlock.RISCV64 (Covers OwnsEvents)

set_option maxRecDepth 65536
set_option maxHeartbeats 20000000

def ResumeKeeps (r : Reg) : Prop :=
  r ≠ 5 ∧ r ≠ 6 ∧ r ≠ 7 ∧ r ≠ 13 ∧ r ≠ 14 ∧ r ≠ 15 ∧ r ≠ 17 ∧
  r ≠ 24 ∧ r ≠ 25 ∧ r ≠ 26 ∧ r ≠ 28 ∧ r ≠ 31

structure AdjacentMatch (start : Call) (c : Cursor start) (level position candidate : Nat) : Prop where
  pc : c.cpu.pc = start.code + 404#64
  previous : candidate < position
  inside : position + 4 ≤ start.input.length
  sameWord : wordAt start position = wordAt start candidate
  index : c.cpu.reg 25 = BitVec.ofNat 64 position
  candidateRegister : c.cpu.reg 15 = BitVec.ofNat 64 candidate
  table : ValidTable start c.memory level (position + 1)

inductive ResumeAt (start : Call) (c : Cursor start) (level ending : Nat) : Prop where
  | suffix : c.cpu.pc = start.code + 812#64 → ResumeAt start c level ending
  | adjacent : ∀ candidate, AdjacentMatch start c level ending candidate → ResumeAt start c level ending
  | search : SearchReady start c level (ending + 1) 32 (retryIndex start level ending) → ResumeAt start c level ending

structure Resumed (start : Call) (before after : Cursor start) (level ending : Nat) (past trace : List Event) : Prop where
  ran : Path image start.code trace before.machine after.machine
  cost : trace.length ≤ 70
  pending : after.cpu.reg 24 = BitVec.ofNat 64 ending
  fixed : SearchFixed start after level
  kept : ∀ r, ResumeKeeps r → after.cpu.reg r = before.cpu.reg r
  outside : ∀ address, ¬start.scratchRegion.contains address 1 →
    after.memory.cells address = before.memory.cells address
  owns : OwnsEvents (fun a => Borrowed start a 1) past trace
  whereNext : ResumeAt start after level ending
  exactTrace : trace = resumedTrace start level ending before.memory
  exactMemory : after.memory = refreshedMemory start level ending before.memory
  action : match resumeAction start level ending before.memory with
    | .suffix => after.cpu.pc = start.code + 812#64
    | .adjacent candidate => AdjacentMatch start after level ending candidate
    | .retry => SearchReady start after level (ending + 1) 32 (retryIndex start level ending)

private theorem sameFixed {start : Call} {a b : Cursor start} {level : Nat}
    (fixed : SearchFixed start a level) (held : ∀ r, ResumeKeeps r → b.cpu.reg r = a.cpu.reg r) :
    SearchFixed start b level :=
  ⟨(held 9 (by unfold ResumeKeeps; decide)).trans fixed.source,
   (held 19 (by unfold ResumeKeeps; decide)).trans fixed.table,
   (held 22 (by unfold ResumeKeeps; decide)).trans fixed.shift,
   (held 23 (by unfold ResumeKeeps; decide)).trans fixed.guard,
   (held 27 (by unfold ResumeKeeps; decide)).trans fixed.multiplier⟩

private theorem priorLen (start : Call) (level pos : Nat) : (refreshPriorTrace start level pos).length = 17 := rfl
private theorem activeLen (start : Call) (level pos candidate : Nat) :
    (refreshActiveTrace start level pos candidate).length = 29 := rfl
private theorem retryLen (start : Call) (pos : Nat) : (retryTrace start pos).length = 18 := rfl

/-- Resume from one complete copy. The fetched dispatch either
terminates the search, starts an adjacent match, or reenters the skip loop. -/
theorem resumeAfterCopy {start : Call} (entry : Entry image start) (a : Cursor start)
    (level previous ending : Nat) (valid : level ≤ 6) (positive : 0 < ending)
    (progress : previous < ending) (fits : ending ≤ start.input.length)
    (pc : a.cpu.pc = start.code + 594#64) (position : a.cpu.reg 25 = BitVec.ofNat 64 ending)
    (fixed : SearchFixed start a level) (table : ValidTable start a.memory level previous)
    (past : List Event) (initialized : ∀ i < 2 * tableCapacity level, Covers past (start.scratch + BitVec.ofNat 64 i)) :
    ∃ after : Cursor start, ∃ trace, Resumed start a after level ending past trace := by
  obtain ⟨b, p0, bPC, bPending, bKeep, bMem⟩ := refreshGate entry a ending fits pc position fixed.guard
  have keepB (r : Reg) (hr : ResumeKeeps r) : b.cpu.reg r = a.cpu.reg r :=
    bKeep r hr.2.2.2.2.2.2.2.1
  have bFixed := sameFixed fixed keepB
  by_cases inside : ending < start.input.length - 15
  · have bTable : ValidTable start b.memory level previous := by rw [bMem]; exact table
    obtain ⟨c, prior⟩ := refreshPredecessor entry b level previous ending valid positive progress (by omega)
      (by simpa [inside] using bPC) ((bKeep 25 (by decide)).trans position) bFixed bTable
    have keepC (r : Reg) (hr : ResumeKeeps r) : c.cpu.reg r = a.cpu.reg r := by
      have priorKeep := keepB r hr
      obtain ⟨p5, p6, p7, _, _, _, p17, _⟩ := hr
      exact (prior.kept r ⟨p5, p6, p7, p17⟩).trans priorKeep
    have cPos := (prior.kept 25 (by unfold PriorKeeps; decide)).trans ((bKeep 25 (by decide)).trans position)
    obtain ⟨d, candidate, active⟩ := refreshMatchEnd entry c level ending valid (by omega)
      prior.pc cPos (sameFixed fixed keepC) prior.table
    let early := refreshGateTrace start.code ++ refreshPriorTrace start level ending
    have earlyRun : Path image start.code early a.machine c.machine := Path.append p0 prior.ran
    have earlyOwn : OwnsEvents (fun a => Borrowed start a 1) past early :=
      (ownsRefreshGate start past).append (prior.owns _)
    have activeOwn := active.owns (past ++ early) (fun i hi => (initialized i hi).extend)
    have keepD (r : Reg) (hr : ResumeKeeps r) : d.cpu.reg r = a.cpu.reg r := by
      have priorKeep := keepC r hr
      obtain ⟨p5, p6, p7, _, _, p15, _, _, _, _, p28, p31⟩ := hr
      exact (active.kept r ⟨p5, p6, p7, p15, p28, p31⟩).trans priorKeep
    have dPending : d.cpu.reg 24 = BitVec.ofNat 64 ending :=
      (active.kept 24 (by unfold ActiveKeeps; decide)).trans
        ((prior.kept 24 (by unfold PriorKeeps; decide)).trans bPending)
    have dPos := (active.kept 25 (by unfold ActiveKeeps; decide)).trans cPos
    have memoryOutside (address : Addr) (outside : ¬start.scratchRegion.contains address 1) :
        d.memory.cells address = a.memory.cells address :=
      (active.outside address outside).trans ((prior.outside address outside).trans (congrArg (fun m => m.cells address) bMem))
    let head := early ++ refreshActiveTrace start level ending candidate
    have headRun : Path image start.code head a.machine d.machine := Path.append earlyRun active.ran
    have headOwn : OwnsEvents (fun a => Borrowed start a 1) past head := earlyOwn.append activeOwn
    have headTime : head.length = 48 := by
      simp only [head, early, List.length_append, priorLen, activeLen]
      rfl
    have selected : candidate = adjacentCandidate start level ending a.memory := by
      rw [active.candidateValue, prior.memory, bMem]
      rfl
    have postMemory : d.memory = refreshedMemory start level ending a.memory := by
      rw [refreshedMemory, ite_eq_left inside, active.memory, prior.memory, bMem]
      rfl
    by_cases equal : wordAt start ending = wordAt start candidate
    · have matchReady : AdjacentMatch start d level ending candidate :=
        ⟨by simpa [equal] using active.pc, active.prior, by omega, equal, dPos, active.candidateRegister, active.table⟩
      refine ⟨d, head, ⟨headRun, by omega, dPending, sameFixed fixed keepD, keepD, memoryOutside,
        headOwn, .adjacent candidate matchReady, ?_, postMemory, ?_⟩⟩
      · rw [resumedTrace, ite_eq_left inside]
        dsimp only
        rw [← selected, ite_eq_left equal, List.append_nil]
      · rw [resumeAction, ite_eq_left inside, ← selected, ite_eq_left equal]
        exact matchReady
    · obtain ⟨after, restarted⟩ := retrySearch entry d level ending valid positive (by omega)
        (by simpa [equal] using active.pc) dPos (sameFixed fixed keepD) active.table
      have held (r : Reg) (hr : ResumeKeeps r) : after.cpu.reg r = a.cpu.reg r := by
        have priorKeep := keepD r hr
        obtain ⟨p5, p6, p7, p13, p14, _, p17, _, p25, p26, _, _⟩ := hr
        exact (restarted.kept r ⟨p5, p6, p7, p13, p14, p17, p25, p26⟩).trans priorKeep
      refine ⟨after, head ++ retryTrace start ending, ⟨Path.append headRun restarted.ran, ?_,
        (restarted.kept 24 (by unfold RetryKeeps; decide)).trans dPending, restarted.ready.fixed,
        held, ?_, headOwn.append (restarted.owns _), .search restarted.ready, ?_,
        restarted.memory.trans postMemory, ?_⟩⟩
      · rw [List.length_append, headTime, retryLen]
        decide
      · intro address outside
        rw [restarted.memory]
        exact memoryOutside address outside
      · rw [resumedTrace, ite_eq_left inside]
        dsimp only
        rw [← selected, ite_eq_right equal]
      · rw [resumeAction, ite_eq_left inside, ← selected, ite_eq_right equal]
        exact restarted.ready
  · have atSuffix : b.cpu.pc = start.code + 812#64 := by simpa [inside] using bPC
    refine ⟨b, refreshGateTrace start.code, ⟨p0, by change 2 ≤ 70; decide, bPending, bFixed, keepB,
      fun address _ => congrArg (fun m => m.cells address) bMem, ownsRefreshGate start past, .suffix atSuffix,
      ?_, ?_, ?_⟩⟩
    · rw [resumedTrace, ite_eq_right inside]
    · rw [refreshedMemory, ite_eq_right inside]
      exact bMem
    · rw [resumeAction, ite_eq_right inside]
      exact atSuffix

end Snappy.CompressBlock.RISCV64

import SnappyProofs.CompressBlock.ARM64CallSpec
import SnappyProofs.CompressBlock.ARM64Replay
import SnappyProofs.CompressBlock.ARM64Mask
import SnappyProofs.CompressBlock.ARM64PermFrame

namespace Snappy.CompressBlock.ARM64

set_option maxRecDepth 4096
set_option maxHeartbeats 1100000

open Arm64

def Access.enabled (m : Memory) : Access → Prop
  | .fetch a => m.canExec a 4 = true
  | .read a n => m.canRead a n = true
  | .write a n => m.canWrite a n = true
  | .retire _ => True

theorem Access.enabled_within {m : Memory} {reads writes executes : Addr → Prop}
    (extent : PermissionsWithin m reads writes executes) {event : Access}
    (available : event.enabled m) : event.within reads writes executes := by
  cases event with
  | fetch a =>
    simp only [Access.enabled, Memory.canExec, allPerm_bytes] at available
    exact fun i hi => extent.exec _ (available i hi)
  | read a n =>
    simp only [Access.enabled, Memory.canRead, Bool.and_eq_true, allPerm_bytes] at available
    exact fun i hi => extent.read _ (available.1 i hi)
  | write a n =>
    simp only [Access.enabled, Memory.canWrite, allPerm_bytes] at available
    exact fun i hi => extent.write _ (available i hi)
  | retire _ => trivial

set_option linter.unusedSimpArgs false in
theorem data_enabled {base : Addr} {s : State} {op : Instr}
    (live : ((program base).evalInst op s).status = .Running) :
    ∀ a ∈ dataAccess s op, a.enabled s.mem := by
  cases op
  case ldr w size signed rt mode =>
    simp only [Program.evalInst, execInstWithSvc] at live
    rcases h : evalAddrMode s mode with ⟨address, wb⟩
    have aligned := success_enabled live
    have read : s.mem.canRead address size.bytes = true :=
      success_enabled (s := s) (message := "permission fault") (by
        simpa only [execLdr, h, aligned, Bool.not_true, Bool.false_eq_true, ite_false] using live)
    intro a member
    simp only [dataAccess, h, List.mem_singleton] at member
    subst a
    exact read
  case str size rt mode =>
    simp only [Program.evalInst, execInstWithSvc] at live
    rcases h : evalAddrMode s mode with ⟨address, wb⟩
    have aligned := success_enabled live
    have write : s.mem.canWrite address size.bytes = true :=
      success_enabled (s := s) (message := "permission fault") (by
        simpa only [execStr, h, aligned, Bool.not_true, Bool.false_eq_true, ite_false] using live)
    intro a member
    simp only [dataAccess, h, List.mem_singleton] at member
    subst a
    exact write
  case ldp w signed rt rt' mode =>
    change (execLdp w signed rt rt' mode s).status = .Running at live
    rw [ldp_body] at live
    rcases h : evalAddrMode s mode with ⟨address, wb⟩
    have aligned := success_enabled live
    simp only [aligned, Bool.not_true, Bool.false_eq_true, ite_false, loadPairBody, h] at live
    let size : MemWidth := if signed then .W32 else pairSize w
    let next := address + (if signed then 4#64 else pairStep w)
    have accessible : (s.mem.canRead address size.bytes && s.mem.canRead next size.bytes) = true :=
      success_enabled live
    have each : s.mem.canRead address size.bytes = true ∧ s.mem.canRead next size.bytes = true := by
      simpa only [Bool.and_eq_true] using accessible
    intro a member
    simp only [dataAccess, h, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl
    · cases signed <;> cases w <;> exact each.1
    · cases signed <;> cases w <;> exact each.2
  case stp w rt rt' mode =>
    change (execStp w rt rt' mode s).status = .Running at live
    rw [stp_body] at live
    rcases h : evalAddrMode s mode with ⟨address, wb⟩
    have aligned := success_enabled live
    simp only [aligned, Bool.not_true, Bool.false_eq_true, ite_false, storePairBody, h] at live
    let size := pairSize w
    let next := address + pairStep w
    have accessible : (s.mem.canWrite address size.bytes && s.mem.canWrite next size.bytes) = true :=
      success_enabled live
    have each : s.mem.canWrite address size.bytes = true ∧ s.mem.canWrite next size.bytes = true := by
      simpa only [Bool.and_eq_true] using accessible
    intro a member
    simp only [dataAccess, h, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl
    · cases w <;> exact each.1
    · cases w <;> exact each.2
  all_goals simp [dataAccess]

/-- A recorded read is architecturally enabled in the pre-retirement memory. -/
theorem Retirement.read_enabled {base : Addr} {op : Instr} {s t : State}
    (step : Retirement base op s t) {address : Addr} {width : Nat}
    (observed : Access.read address width ∈ observation s t op) :
    s.mem.canRead address width = true := by
  have live := step.afterRunning
  rw [← step.evaluated] at live
  simp only [observation, List.mem_cons, List.mem_append, List.not_mem_nil, reduceCtorEq, false_or, or_false] at observed
  exact data_enabled (base := base) live _ observed

theorem Retirement.permissions {base : Addr} {op : Instr} {s t : State}
    (step : Retirement base op s t) (a : Addr) : t.mem.perm a = s.mem.perm a :=
  (FetchedStep.exec step.image step.running step.pc step.opcode step.evaluated).permissions a

theorem Retirement.access_within {base : Addr} {op : Instr} {s t : State}
    (step : Retirement base op s t) {reads writes executes : Addr → Prop}
    (limits : PermissionsWithin s.mem reads writes executes) :
    ∀ a ∈ observation s t op, a.within reads writes executes := by
  obtain ⟨_, code, _⟩ := step.image step.index
  have live := step.afterRunning
  rw [← step.evaluated] at live
  intro a has
  apply Access.enabled_within limits
  simp only [observation, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at has
  rcases has with (eq | access) | eq
  · subst a
    unfold Access.enabled
    rw [step.pc]
    exact code
  · exact data_enabled (base := base) live a access
  · subst a
    trivial

theorem Invocation.access_within {base : Addr} {s t : State} {count : Nat} {trace : List Access}
    (invocation : Invocation base s t count trace) {reads writes executes : Addr → Prop}
    (limits : PermissionsWithin s.mem reads writes executes) :
    ∀ a ∈ trace, a.within reads writes executes := by
  induction invocation with
  | returned last => exact last.access_within limits
  | executed first _ _ rest =>
    intro a has
    rcases List.mem_append.mp has with h | h
    · exact first.access_within limits a h
    · exact rest (limits.ofPerm first.permissions) a h

end Snappy.CompressBlock.ARM64

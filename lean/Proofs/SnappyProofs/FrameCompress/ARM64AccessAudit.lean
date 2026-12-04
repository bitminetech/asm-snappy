import SnappyProofs.FrameCompress.ARM64TraceBridge
import SnappyProofs.FrameCompress.ARM64CountedReplay
import SnappyProofs.FrameCompress.ARM64Mask
import SnappyProofs.CompressBlock.ARM64AllowedTrace

namespace Snappy.FrameCompress.ARM64

open Arm64
open Snappy.UncompressBlock.ARM64 (Access)
open Snappy.CompressBlock.ARM64 (PermissionsWithin allPerm_bytes data_enabled observation)

private theorem shares_eval (base : Addr) (op : Instr) (s : State) (accepted : boundedOp op = true) :
    (Snappy.CompressBlock.ARM64.program base).evalInst op s = (program base).evalInst op s := by
  cases op <;> first | rfl | contradiction

private def liftAccess : Snappy.CompressBlock.ARM64.Access → Option Access
  | .fetch pc => some ⟨.fetch, pc, 4⟩
  | .read a width => some ⟨.read, a, width⟩
  | .write a width => some ⟨.write, a, width⟩
  | .retire _ => none

private theorem trace_of_accesses (records : List Snappy.CompressBlock.ARM64.Access) :
    Encoder.trace records = records.filterMap liftAccess := by
  induction records with
  | nil => rfl
  | cons event rest ih => cases event <;> simp [Encoder.trace, List.filterMap_cons, liftAccess, ih]

private theorem audit_step {s : Invocation} {before after : State} {events : List Access}
    (code : eligible s before.pc) (retirement : Retired s.place.code before after events)
    (accepted : ∀ op, (program s.place.code).fetchMem before.mem before.pc = some op → boundedOp op = true)
    (allowed : PermissionsWithin before.mem (reads s) (writes s) (allowedExec s))
    (running : after.status = .Running) :
    (∀ access ∈ events, accessGrant s access) ∧
      (∀ a, after.mem.perm a = before.mem.perm a) ∧
      (∀ a, ¬writes s a → after.mem.cells a = before.mem.cells a) := by
  obtain ⟨op, _, fetched, evaluated, observed⟩ := retirement
  have facts := bounded_effects s.place.code before op (accepted op fetched)
  have memoryFrame : OrdinaryEffects before after op := evaluated ▸ facts
  have each : ∀ access ∈ events, accessGrant s access := by
    intro event member
    rw [observed, ← encoder_observation before after op, trace_of_accesses, List.mem_filterMap] at member
    obtain ⟨item, seen, shape⟩ := member
    simp only [observation, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at seen
    rcases seen with (rfl | data) | rfl
    · cases Option.some.inj shape
      exact code
    · have live : ((Snappy.CompressBlock.ARM64.program s.place.code).evalInst op before).status = .Running := by
        rw [shares_eval _ _ _ (accepted op fetched), evaluated, running]
      have enabled := data_enabled (base := s.place.code) live item data
      cases item with
      | fetch address =>
        exfalso
        cases op <;> simp [Snappy.CompressBlock.ARM64.dataAccess] at data
      | read address count =>
        cases Option.some.inj shape
        simp only [Snappy.CompressBlock.ARM64.Access.enabled, Memory.canRead, Bool.and_eq_true,
          allPerm_bytes] at enabled
        exact fun i hi => allowed.read _ (enabled.1 i hi)
      | write address count =>
        cases Option.some.inj shape
        simp only [Snappy.CompressBlock.ARM64.Access.enabled, Memory.canWrite, allPerm_bytes] at enabled
        exact fun i hi => allowed.write _ (enabled i hi)
      | retire pc => cases shape
    · cases shape
  refine ⟨each, memoryFrame.permissions, ?_⟩
  intro a outside
  apply memoryFrame.outside
  intro touched
  obtain ⟨event, seen, wrote, i, within, exactByte⟩ := touched
  have granted := each event (observed ▸ seen) i within
  apply outside
  rw [exactByte]
  simpa only [wrote] using granted

theorem Counted.audit {s : Invocation} {before finish : State} {n : Nat} {events : List Access}
    (path : Counted s.place.code (eligible s) before finish n events)
    (maps : PermissionsWithin before.mem (reads s) (writes s) (allowedExec s))
    (live : finish.status = .Running) :
    (∀ access ∈ events, accessGrant s access) ∧
      (∀ a, finish.mem.perm a = before.mem.perm a) ∧
      (∀ a, ¬writes s a → finish.mem.cells a = before.mem.cells a) := by
  induction path with
  | done => exact ⟨by simp, fun _ => rfl, fun _ _ => rfl⟩
  | more code first permitted tail ih =>
    obtain ⟨observed, same, frame⟩ := audit_step code first permitted maps (tail.entry_running live)
    obtain ⟨next, permissions, cells⟩ := ih (maps.ofPerm same) live
    refine ⟨?_, fun a => (permissions a).trans (same a), fun a outside =>
      (cells a outside).trans (frame a outside)⟩
    intro event seen
    rcases List.mem_append.mp seen with past | future
    · exact observed event past
    · exact next event future

theorem Counted.preserved {s : Invocation} {before finish : State} {n : Nat} {events : List Access}
    (path : Counted s.place.code (eligible s) before finish n events)
    (granted : ∀ access ∈ events, accessGrant s access) :
    (∀ a, finish.mem.perm a = before.mem.perm a) ∧
      (∀ a, ¬writes s a → finish.mem.cells a = before.mem.cells a) := by
  induction path with
  | done => exact ⟨fun _ => rfl, fun _ _ => rfl⟩
  | @more before mid after seen count rest _ first permitted _ ih =>
    obtain ⟨op, _, fetched, evaluated, observed⟩ := first
    have facts := bounded_effects s.place.code before op (permitted op fetched)
    have frame : OrdinaryEffects before mid op := evaluated ▸ facts
    obtain ⟨perm, effect⟩ := ih (fun access h => granted access (List.mem_append_right _ h))
    refine ⟨fun a => (perm a).trans (frame.permissions a), fun a outside =>
      (effect a outside).trans (frame.outside a ?_)⟩
    intro touched
    obtain ⟨event, seen, wrote, i, within, exactByte⟩ := touched
    have h := granted event (List.mem_append_left _ (observed ▸ seen)) i within
    exact outside (by simpa only [wrote, ← exactByte] using h)

theorem masked_footprint {s t : Invocation} {n : Nat} {events : List Access}
    (entry : CallEntry s) (run : completed s t n events) : footprint s t events := by
  let limited := masked s
  obtain ⟨after, count, accesses, path, _, outcome⟩ :=
    replay_frame_compress limited entry.1.masked entry.2.masked
  have physical : Counted s.place.code (eligible s) limited.cpu after count accesses :=
    MachinePath.counted (s := s) path
  have legal := (physical.audit (masked_permissions s) outcome.live).1
  obtain ⟨memory, _, lifted⟩ := physical.replay outcome.live (masked_refines s)
  have native : Counted s.place.code (eligible s) s.cpu (after.setMem memory) count accesses := lifted
  have returned : (after.setMem memory).pc = s.cpu.readReg64 .lr := outcome.ret
  have stop := native.complete returned entry.1.link_not_eligible (native.nonzero_at_continuation entry.1 returned)
  obtain ⟨final, _, trace⟩ := run.2.deterministic stop
  have safety := native.preserved legal
  have rejection : capacityRefused s → ∀ a, ¬regionByte (frameRegion s) a → t.cpu.mem.cells a = s.cpu.mem.cells a := by
    obtain ⟨_, _, _, completedRun, _, _, result⟩ := replay_completed s entry
    have agree := (run.2.deterministic completedRun.2).1
    rw [agree]
    exact result.refusedEffects
  exact ⟨trace.symm ▸ legal, final.symm ▸ safety.1, final.symm ▸ safety.2, rejection⟩

theorem completed_correct {s t : Invocation} {n : Nat} {events : List Access}
    (entry : CallEntry s) (run : completed s t n events) :
    n ≤ bound s ∧ reference s t ∧ footprint s t events ∧ abi s t ∧ expected.effects s t := by
  obtain ⟨cost, result, stable, effects⟩ := completed_functional entry run
  exact ⟨cost, result, masked_footprint entry run, stable, effects⟩

end Snappy.FrameCompress.ARM64

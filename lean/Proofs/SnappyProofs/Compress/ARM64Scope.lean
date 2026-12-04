import SnappyProofs.Compress.ARM64FrameEffect
import SnappyProofs.Compress.ARM64Mask
import SnappyProofs.Compress.ARM64Temporal

namespace Snappy.Compress.ARM64

open Arm64
open Snappy.CompressBlock.ARM64
  (PermissionsWithin InExtent ReadOwnership PreviouslyWritten observation dataAccess data_enabled allNoLazy_bytes)

def Access.Within (start : Invocation) (access : Access) : Prop :=
  ∀ i < access.bytes, let a := access.base + BitVec.ofNat 64 i
    match access.kind with
    | .fetch => ExecByte start a
    | .read => ReadByte start a
    | .write => WritableByte start a

def Access.Reads (a : Addr) (event : Access) : Prop :=
  event.kind = .read ∧ InExtent event.base event.bytes a

def Access.Writes (a : Addr) (event : Access) : Prop :=
  event.kind = .write ∧ InExtent event.base event.bytes a

def OwnsByte (a : Addr) (initial : Prop) : List Access → Prop
  | [] => True
  | access :: rest => (access.Reads a → initial) ∧ OwnsByte a (initial ∨ access.Writes a) rest

def Granted (start : Invocation) (trace : List Access) : Prop :=
  (∀ event ∈ trace, Access.Within start event) ∧
  (∀ a, ScratchByte start a → OwnsByte a False trace)

abbrev EncoderAccess := Snappy.CompressBlock.ARM64.Access

private theorem Encoder.projects_scope {start : Invocation} {raw : List EncoderAccess}
    (correct : ∀ event ∈ raw, Snappy.CompressBlock.ARM64.Access.within
      (ReadByte start) (WritableByte start) (ExecByte start) event) :
    ∀ event ∈ Encoder.accesses raw, Access.Within start event := by
  induction raw with
  | nil => simp [Encoder.accesses]
  | cons first tail ih =>
    have head := correct first List.mem_cons_self
    have last := ih fun e has => correct e (List.mem_cons_of_mem _ has)
    intro e member
    cases first <;> simp only [Encoder.accesses, List.mem_cons] at member
    all_goals first | exact last e member | (rcases member with same | seen; subst_vars; exact head) | exact last e seen
    all_goals exact last e (by assumption)

private theorem Encoder.projects_ownership {a : Addr} {initial : Prop} {raw : List EncoderAccess}
    (owned : ReadOwnership a initial raw) : OwnsByte a initial (Encoder.accesses raw) := by
  induction raw generalizing initial with
  | nil => trivial
  | cons first tail ih =>
    cases first
    case fetch =>
      constructor
      · intro read
        cases read.1
      · apply ih
        exact owned.2.weaken (fun h => h.elim Or.inl False.elim)
    case read =>
      constructor
      · intro read
        exact owned.1 read.2
      · apply ih
        exact owned.2.weaken (fun h => h.elim Or.inl False.elim)
    case write =>
      constructor
      · intro read
        cases read.1
      · apply ih
        apply owned.2.weaken
        intro took
        exact took.elim Or.inl (fun wrote => .inr ⟨rfl, wrote⟩)
    case retire =>
      exact ih (owned.2.weaken (fun h => h.elim id False.elim))

private theorem fetch_permission {base : Addr} {s : State} {op : Instr}
    (fetch : (program base).fetchMem s.mem s.pc = some op) :
    s.mem.canExec s.pc 4 = true := by
  change (if s.pc.toNat % 4 ≠ 0 then none else if !s.mem.canExec s.pc 4 then _ else _) = some op at fetch
  split at fetch
  · contradiction
  · split at fetch
    · contradiction
    · rename_i a
      cases h : s.mem.canExec s.pc 4 <;> simp_all

private theorem observation_enabled {base : Addr} {s : State} {op : Instr}
    (fetch : (program base).fetchMem s.mem s.pc = some op)
    (live : ((program base).evalInst op s).status = .Running) :
    ∀ e ∈ observation s ((program base).evalInst op s) op,
      Snappy.CompressBlock.ARM64.Access.enabled s.mem e := by
  intro e member
  simp only [observation, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at member
  rcases member with (rfl | data) | rfl
  · exact fetch_permission fetch
  · apply data_enabled (base := base) (s := s) (op := op) _ e data
    exact live
  · trivial

private theorem step_owns {base : Addr} {s : State} {op : Instr}
    (fetch : (program base).fetchMem s.mem s.pc = some op)
    (live : ((program base).evalInst op s).status = .Running) (a : Addr) :
    ReadOwnership a (s.mem.isLazyFree a = false) (observation s ((program base).evalInst op s) op) := by
  apply ReadOwnership.fromReads
  intro e member read
  cases e with
  | read address width =>
    obtain ⟨i, inside, rfl⟩ := read
    have granted : s.mem.canRead address width = true := observation_enabled fetch live _ member
    rw [Memory.canRead, Bool.and_eq_true, allNoLazy_bytes] at granted
    exact granted.2 i inside
  | fetch | write | retire => contradiction

private theorem kept_or_wrote {base : Addr} {s : State} {op : Instr}
    (supported : Ordinary op = true ∨ Snappy.CompressBlock.ARM64.permitted op = true)
    (a : Addr) (afterReady : ((program base).evalInst op s).mem.isLazyFree a = false) :
    s.mem.isLazyFree a = false ∨ PreviouslyWritten a (observation s ((program base).evalInst op s) op) := by
  classical
  by_cases wrote : PreviouslyWritten a (observation s ((program base).evalInst op s) op)
  · exact .inr wrote
  · left
    have kept := eval_frame base s op a supported fun event member writes =>
      wrote ⟨event, List.mem_cons_of_mem _ (List.mem_append_left _ member), writes⟩
    simpa only [Memory.isLazyFree, Memory.rawPerm, kept] using afterReady

private theorem ActualPath.measured {start : Invocation} {base : Addr} {n : Nat} {trace : List Access} {s t : State}
    (path : ActualPath base n trace s t) (live : t.status = .Running)
    (permissions : PermissionsWithin s.mem (ReadByte start) (WritableByte start) (ExecByte start)) :
    ∃ raw, trace = Encoder.accesses raw ∧
      (∀ event ∈ raw, Snappy.CompressBlock.ARM64.Access.within (ReadByte start) (WritableByte start) (ExecByte start) event) ∧
      ∀ a, ReadOwnership a (s.mem.isLazyFree a = false) raw := by
  induction path with
  | stop s => exact ⟨[], rfl, by simp, fun _ => trivial⟩
  | @step first final n trace op code running fetched tail ih =>
    have supported := source_ordinary code
    have after := tail.entry_running live
    have nextPerm := permissions.ofPerm (preserves_environment base first op supported).permission
    obtain ⟨raw, traceEq, scope, scratch⟩ := ih live nextPerm
    refine ⟨observation first ((program base).evalInst op first) op ++ raw, ?_, ?_, ?_⟩
    · rw [Encoder.accesses_append, Encoder.access_observed, traceEq]
    · intro event member
      rcases List.mem_append.mp member with here | later
      · exact Snappy.CompressBlock.ARM64.Access.enabled_within permissions
          (observation_enabled fetched after _ here)
      · exact scope event later
    · intro a
      exact (step_owns fetched after a).append ((scratch a).weaken (kept_or_wrote supported a))

theorem ActualPath.scoped_grants {start : Invocation} {n : Nat} {trace : List Access} {finish : State}
    (path : ActualPath start.cpu.pc n trace (scopedInvocation start).cpu finish)
    (live : finish.status = .Running) (entry : Entry start) : Granted start trace := by
  obtain ⟨raw, log, scopedRules, initialized⟩ := path.measured live (scoped_permissions start)
  rw [log]
  refine ⟨Encoder.projects_scope scopedRules, ?_⟩
  intro a privateScratch
  apply Encoder.projects_ownership
  apply (initialized a).weaken
  intro defaultReady
  have readable : ((maskedMemory start).perm a).r = true := by
    obtain ⟨i, lower, upper, rfl⟩ := privateScratch
    have permits := (entry.scoped_entry.scratchRead)
    rw [Snappy.CompressBlock.ARM64.allPerm_bytes] at permits
    have marks := permits i upper
    simpa only [scopedInvocation, State.setMem, scopedMemory, Snappy.CompressBlock.ARM64.quarantine_perm] using marks
  have hidden := Snappy.CompressBlock.ARM64.quarantine_marked (maskedMemory start) (ScratchByte start) a
    readable privateScratch
  change (scopedMemory start).isLazyFree a = false at defaultReady
  rw [scopedMemory, hidden] at defaultReady
  contradiction

end Snappy.Compress.ARM64

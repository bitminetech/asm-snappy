import SnappyProofs.CompressBlock.ARM64MemoryIsolation

namespace Snappy.CompressBlock.ARM64

open Arm64

def Access.Reads (location : Addr) : Access → Prop
  | .read addr count => InExtent addr count location
  | _ => False

def PreviouslyWritten (location : Addr) (trace : List Access) : Prop :=
  ∃ event ∈ trace, event.Writes location

/-- At this byte, each read uses an initial grant or an earlier store in
the same observation list. -/
def ReadOwnership (location : Addr) (initial : Prop) : List Access → Prop
  | [] => True
  | access :: rest =>
    (access.Reads location → initial) ∧ ReadOwnership location (initial ∨ access.Writes location) rest

theorem ReadOwnership.weaken {a : Addr} {trace : List Access} {p q : Prop}
    (owns : ReadOwnership a p trace) (permit : p → q) : ReadOwnership a q trace := by
  induction trace generalizing p q with
  | nil => trivial
  | cons access rest ih =>
    exact ⟨fun read => permit (owns.1 read), ih owns.2 (Or.imp_left permit)⟩

theorem ReadOwnership.fromReads {a : Addr} {trace : List Access} {p : Prop}
    (reads : ∀ event ∈ trace, event.Reads a → p) : ReadOwnership a p trace := by
  induction trace generalizing p with
  | nil => trivial
  | cons access rest ih =>
    refine ⟨reads access (by simp), ih ?_⟩
    intro event appears load
    exact .inl (reads event (List.mem_cons_of_mem _ appears) load)

theorem ReadOwnership.append {a : Addr} {left right : List Access} {p : Prop}
    (first : ReadOwnership a p left) (last : ReadOwnership a (p ∨ PreviouslyWritten a left) right) :
    ReadOwnership a p (left ++ right) := by
  induction left generalizing p with
  | nil =>
    simp only [List.nil_append]
    exact last.weaken (by simp [PreviouslyWritten])
  | cons access rest ih =>
    refine ⟨first.1, ih first.2 ?_⟩
    apply last.weaken
    intro permit
    rcases permit with old | ⟨event, seen, write⟩
    · exact .inl (.inl old)
    · rcases List.mem_cons.mp seen with rfl | inRest
      · exact .inl (.inr write)
      · exact .inr ⟨event, inRest, write⟩

private theorem Retirement.read_initialized {base : Addr} {op : Instr} {s t : State}
    (retired : Retirement base op s t) (a : Addr) :
    ReadOwnership a (s.mem.isLazyFree a = false) (observation s t op) := by
  apply ReadOwnership.fromReads
  intro event observed read
  cases event with
  | read address width =>
    obtain ⟨i, fits, rfl⟩ := read
    have canRead := retired.read_enabled observed
    rw [Memory.canRead, Bool.and_eq_true, allNoLazy_bytes] at canRead
    exact canRead.2 i fits
  | fetch | write | retire => contradiction

private theorem Retirement.became_initialized {base : Addr} {op : Instr} {s t : State}
    (retired : Retirement base op s t) (a : Addr) (ready : t.mem.isLazyFree a = false) :
    s.mem.isLazyFree a = false ∨ PreviouslyWritten a (observation s t op) := by
  classical
  by_cases write : PreviouslyWritten a (observation s t op)
  · exact .inr write
  · left
    have same := retired.frame a (fun event member wrote => write ⟨event, member, wrote⟩)
    simpa only [Memory.isLazyFree, Memory.rawPerm, same] using ready

theorem Invocation.initialized_reads {base : Addr} {s t : State} {count : Nat} {trace : List Access}
    (run : Invocation base s t count trace) (a : Addr) :
    ReadOwnership a (s.mem.isLazyFree a = false) trace := by
  induction run with
  | returned last => exact last.read_initialized a
  | executed first _ _ ih =>
    exact (first.read_initialized a).append (ih.weaken (first.became_initialized a))

/-- Actual scratch reads are justified by earlier writes even under a
quarantine of every prior scratch byte. The architectural replay into the
real mapping yields the same count, decoded events and finish. -/
theorem Invocation.scratch_ownership {base : Addr} {s t : State} {count : Nat} {trace : List Access}
    (entry : TightCallEntry base s) (separate : ScratchIsolation base s 3)
    (run : Invocation base s t count trace) {a : Addr} (scratch : scratchByte s a) :
    ReadOwnership a False trace := by
  obtain ⟨other, _, _, _, checked⟩ := compress_call_tight (quarantine_entry entry separate)
  obtain ⟨_, _, actual⟩ := checked.runs.replay (safeRefines entry entry (PublicMemoryAgree.refl s))
  have original : (s.setMem (safeMemory base s)).setMem s.mem = s := by cases s; rfl
  rw [original] at actual
  obtain ⟨_, _, same⟩ := actual.deterministic run
  rw [← same]
  apply (checked.runs.initialized_reads a).weaken
  have mapped : ((callMemory base s).perm a).r = true := by
    obtain ⟨i, inside, rfl⟩ := scratch
    have read := (mask_entry entry).work.scratchRead 0 32768 (by decide)
    rw [allPerm_bytes] at read
    have granted := read i inside
    change ((callMemory base s).perm (s.readReg64 .x1 + 0#64 + BitVec.ofNat 64 i)).r = true at granted
    simpa only [BitVec.add_zero] using granted
  have marked := quarantine_marked (callMemory base s) (hiddenByte s) a mapped (.inl scratch)
  change (safeMemory base s).isLazyFree a = true at marked
  intro has
  rw [show (s.setMem (safeMemory base s)).mem.isLazyFree a = true from marked] at has
  contradiction

end Snappy.CompressBlock.ARM64

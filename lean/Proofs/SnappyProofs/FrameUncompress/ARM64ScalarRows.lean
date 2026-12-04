import SnappyProofs.FrameUncompress.ARM64NativeOwnership

namespace Snappy.FrameUncompress.ARM64

open Arm64
open Snappy.UncompressBlock.ARM64 (Access)

set_option maxRecDepth 21000
set_option maxHeartbeats 6500000

def noData : Instr → Bool
  | .ldr .. | .ldp .. | .str .. | .stp .. => false
  | _ => true

theorem nativeNoData (row : Row) (safe : (decoded row.1).any noData = true) :
    nativeRow row = [⟨.fetch, row.2.pc, 4⟩] := by
  cases opcode : decoded row.1 with
  | none => simp [opcode] at safe
  | some instruction =>
    simp only [opcode, Option.any_some] at safe
    unfold nativeRow
    rw [opcode, Option.map_some, Option.getD_some]
    cases instruction <;> first | rfl | cases safe

theorem NativeGrants.onlyFetch {s : Invocation} {rows : List Row}
    (pure : ∀ row ∈ rows, (decoded row.1).any noData = true) : NativeGrants s rows := by
  intro event observed
  obtain ⟨row, placed, rowEvent⟩ := List.mem_flatMap.mp observed
  rw [nativeNoData row (pure row placed)] at rowEvent
  obtain rfl := List.mem_singleton.mp rowEvent
  constructor
  · intro wrong
    cases wrong
  · intro wrong
    cases wrong

def sequentialFetch (base : Addr) (sites : List Nat) : List Access :=
  sites.map (fun i => ⟨.fetch, base + BitVec.ofNat 64 (4 * i), 4⟩)

theorem DataGrants.fetch {s : Invocation} (base : Addr) (sites : List Nat) : DataGrants s (sequentialFetch base sites) := by
  intro event observed
  obtain ⟨_, _, rfl⟩ := List.mem_map.mp observed
  constructor <;> intro impossible <;> cases impossible

theorem checkedSitesTrace {base : Addr} {rows : List Row} {before after : State}
    (replay : WrapperSteps base rows before after)
    (pure : ∀ row ∈ rows, (decoded row.1).any noData = true) :
    NativeTrace rows = sequentialFetch base (rows.map fun row => row.1.val) := by
  induction replay with
  | done _ => rfl
  | @step rest before middle after site pc image retired tail ih =>
    have first := nativeNoData (site, before) (pure _ (by simp))
    have following := ih (fun row inside => pure row (List.mem_cons_of_mem _ inside))
    simp only [NativeTrace, List.flatMap_cons, sequentialFetch, List.map_cons, first, List.singleton_append]
    rw [pc]
    exact congrArg (fun more => ⟨.fetch, address base site, 4⟩ :: more) following

theorem stepsOnly {origin : Invocation} {before after : State} {rows : List Row} {sites : List Nat}
    (entry : Entry origin) (path : WrapperSteps origin.code rows before after)
    (listed : rows.map (fun row => row.1.val) = sites)
    (check : ∀ site : Site, site.val ∈ sites → (decoded site).any noData = true) :
    ActualPath origin rows.length (sequentialFetch origin.code sites) before after ∧
      ∀ earlier, Owned origin earlier (sequentialFetch origin.code sites) := by
  have pure (row : Row) (present : row ∈ rows) : (decoded row.1).any noData = true := by
    apply check
    rw [← listed]
    exact List.mem_map.mpr ⟨row, present, rfl⟩
  rw [← listed, ← checkedSitesTrace path pure]
  exact ⟨wrapperNativePath entry path, nativeGrantsOwned entry path (NativeGrants.onlyFetch pure)⟩

theorem nativeTraceOfSites {base : Addr} {before after : State} {rows : List Row} {sites : List Nat}
    (path : WrapperSteps base rows before after) (listed : rows.map (fun row => row.1.val) = sites)
    (check : ∀ site : Site, site.val ∈ sites → (decoded site).any noData = true) :
    NativeTrace rows = sequentialFetch base sites := by
  rw [← listed]
  apply checkedSitesTrace path
  intro row present
  apply check
  rw [← listed]
  exact List.mem_map.mpr ⟨row, present, rfl⟩

end Snappy.FrameUncompress.ARM64

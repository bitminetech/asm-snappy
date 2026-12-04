import SnappyProofs.FrameUncompress.ARM64StoreEffects
import SnappyProofs.FrameUncompress.ARM64Ownership
import SnappyProofs.FrameUncompress.ARM64Environment
import SnappyProofs.FrameUncompress.ARM64CalleeTrace

namespace Snappy.FrameUncompress.ARM64

open Arm64
open Snappy.ReadLength.ARM64 (Region containsOffset)
open Snappy.UncompressBlock.ARM64 (Access StoresAt)

set_option maxRecDepth 26000
set_option maxHeartbeats 7600000

private def writesMemory : Instr → Bool
  | .str .. | .stp .. => true
  | _ => false

private theorem storeRequired {s : State} {op : Instr} {a : Addr} (stored : StoresAt (nativeAccess s op) a) :
    writesMemory op = true := by
  obtain ⟨access, logged, write, _⟩ := stored
  cases op <;> try rfl
  all_goals
    simp only [nativeAccess, Snappy.UncompressBlock.ARM64.instructionAccess,
      List.mem_cons, List.not_mem_nil, or_false] at logged
    first
    | (subst access; cases write)
    | (rcases logged with rfl | rfl <;> cases write)
    | (rcases logged with rfl | rfl | rfl <;> cases write)

private theorem crcStoreIndex :
    ∀ i : Fin Snappy.Crc32c.ARM64.words.length,
      (decode Snappy.Crc32c.ARM64.words[i.val]).any writesMemory = true → i.val = 17 := by
  decide +kernel

private theorem pcInCode {origin : Invocation} (entry : Entry origin) {r : Region}
    (code : r ∈ codeRegions origin) {i : Nat} (fits : i < r.size) :
    r.contains ⟨r.base + BitVec.ofNat 64 i, 1⟩ :=
  containsOffset (entry.valid _ (by simp [code])) (i := i) (by omega) (by decide)

private theorem observedStores {origin : Invocation} {s : State} {op : Instr} {a : Addr}
    (entry : Entry origin) (known : LinkedOpcode origin s.pc op)
    (writes : StoresAt (nativeAccess s op) a) : StoresAt (observeAccess origin.code s op) a := by
  cases known with
  | wrapper i atSite _ =>
    have region : (wrapperRegion origin).contains ⟨s.pc, 1⟩ := by
      rw [atSite]
      apply pcInCode entry (by simp [codeRegions]) (i := 4 * i.val)
      have h := i.isLt
      change i.val < 144 at h
      change 4 * i.val < 576
      omega
    have distinct := (List.pairwise_cons.mp entry.codeSeparate).1 (checksumRegion origin) (by simp)
    simpa only [observeAccess, notCRC distinct region, Bool.false_eq_true, ite_false] using writes
  | reader i atSite _ =>
    have region : (readerRegion origin).contains ⟨s.pc, 1⟩ := by
      rw [atSite]
      apply pcInCode entry (by simp [codeRegions]) (i := 4 * i.val)
      have h := i.isLt
      change i.val < 24 at h
      change 4 * i.val < 96
      omega
    simpa only [observeAccess, notCRC (readerApartCRC entry) region, Bool.false_eq_true, ite_false] using writes
  | block i atSite _ =>
    have region : (blockRegion origin).contains ⟨s.pc, 1⟩ := by
      rw [atSite]
      apply pcInCode entry (by simp [codeRegions]) (i := 4 * i.val)
      have h := i.isLt
      change 4 * i.val < 380
      omega
    simpa only [observeAccess, notCRC (blockApartCRC entry) region, Bool.false_eq_true, ite_false] using writes
  | checksum i atSite inst =>
    have yes : (decode Snappy.Crc32c.ARM64.words[i.val]).any writesMemory = true := by
      rw [inst]
      exact storeRequired writes
    have same : i = ⟨17, by decide⟩ := Fin.ext (crcStoreIndex i yes)
    subst i
    have effect : op = .str .X64 .x5 (.Offset .x1 0) :=
      Option.some.inj (inst.symm.trans (by decide +kernel))
    subst op
    have pc : s.pc = crcBase origin.code + 68#64 := atSite
    have region : (checksumRegion origin).contains ⟨s.pc, 1⟩ := by
      rw [pc]
      exact pcInCode entry (by simp [codeRegions]) (i := 68) (by change 68 < 80; decide)
    have route : crcPC origin.code s.pc = true := by
      unfold crcPC
      apply decide_eq_true
      change (crcBase origin.code).toNat ≤ s.pc.toNat ∧ s.pc.toNat + 1 ≤ (crcBase origin.code).toNat + 80 at region
      exact ⟨region.1, by have := region.2; omega⟩
    obtain ⟨access, found, write, lane⟩ := writes
    simp only [nativeAccess, Snappy.UncompressBlock.ARM64.instructionAccess, List.mem_cons,
      List.not_mem_nil, or_false] at found
    rcases found with rfl | rfl
    · cases write
    · let operation : Access := ⟨.write, s.readReg64 .x1, 8⟩
      have logged : operation ∈ observeAccess origin.code s (.str .X64 .x5 (.Offset .x1 0)) := by
        rw [observeAccess, ite_eq_left route, Snappy.Crc32c.ARM64.observed_at pc]
        simp [operation, crcAccess, Snappy.Crc32c.ARM64.site]
      refine ⟨operation, logged, rfl, ?_⟩
      change Touched ⟨.write, s.readReg64 .x1 + (0 : Addr), 8⟩ a at lane
      have zero : s.readReg64 .x1 + (0 : Addr) = s.readReg64 .x1 := BitVec.add_zero _
      rw [zero] at lane
      exact lane

private theorem disjointFromCode {origin : Invocation} (entry : Entry origin) {a : Addr}
    (code : FetchByte origin a) (write : MutableByte origin a) : False := by
  obtain ⟨region, codeMember, here⟩ := code
  obtain ⟨target, writeMember, there⟩ := write
  exact regionPointDisjoint (entry.writesSeparate target writeMember region (List.mem_append_left _ codeMember)) there here

private theorem noStoresInCode {origin : Invocation} {earlier trace : List Access} (entry : Entry origin)
    (own : Owned origin earlier trace) {a : Addr} (code : FetchByte origin a) : ¬StoresAt trace a := by
  rintro ⟨access, listed, write, lane⟩
  obtain ⟨before, after, order⟩ := List.mem_iff_append.mp listed
  have grant := own.prefixAt order a lane
  rw [write] at grant
  exact disjointFromCode entry code grant

theorem pathEnvironment {origin : Invocation} {before after : State} {n : Nat} {trace earlier : List Access}
    (entry : Entry origin) (actual : ActualPath origin n trace before after)
    (intact : CodeIntact origin before) (owned : Owned origin earlier trace) : EnvironmentPreserved before after := by
  induction actual generalizing earlier with
  | stop _ => exact .refl _
  | @step start finish count tail op place running fetched rest ih =>
    have known := extractLinkedOpcode entry intact place fetched
    have allowed := known.scalar
    obtain ⟨head, tailOwned⟩ := owned.split
    have nextIntact : CodeIntact origin ((program origin.code).evalInst op start) := by
      intro a code
      have unwritten : ¬StoresAt (nativeAccess start op) a :=
        fun collision => noStoresInCode entry head code (observedStores entry known collision)
      exact (scalarCells origin.code start op allowed a unwritten).trans (intact a code)
    exact (scalarEnvironment origin.code start op allowed).trans (ih nextIntact tailOwned)

end Snappy.FrameUncompress.ARM64

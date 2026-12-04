import SnappyProofs.FrameUncompress.ARM64Ownership

namespace Snappy.FrameUncompress.ARM64

open Arm64
open Snappy.ReadLength.ARM64 (containsOffset)
open Snappy.UncompressBlock.ARM64 (Access)

set_option maxRecDepth 23000
set_option maxHeartbeats 6400000

def nativeRow (row : Row) : List Access :=
  ((decoded row.1).map (nativeAccess row.2)).getD []

def NativeTrace (rows : List Row) : List Access := rows.flatMap nativeRow

def nativeData (row : Row) : List Access := (nativeRow row).drop 1

def indexedNativeTrace (base : Addr) (rows : List Row) : List Access :=
  rows.flatMap fun row => ⟨.fetch, address base row.1, 4⟩ :: nativeData row

theorem nativeRowSplit (row : Row) : nativeRow row = ⟨.fetch, row.2.pc, 4⟩ :: nativeData row := by
  have someCode := all_decode row.1
  cases decodedInstruction : decoded row.1 with
  | none => simp [decodedInstruction] at someCode
  | some op =>
    have fetch : ∃ data, nativeAccess row.2 op = ⟨.fetch, row.2.pc, 4⟩ :: data := by
      cases op <;> exact ⟨_, rfl⟩
    obtain ⟨data, shape⟩ := fetch
    simp only [nativeData, nativeRow, decodedInstruction, Option.map_some, Option.getD_some,
      shape, List.drop_succ_cons, List.drop_zero]

theorem indexedNativeTraceActual {base : Addr} {rows : List Row} {before after : State}
    (path : WrapperSteps base rows before after) : NativeTrace rows = indexedNativeTrace base rows := by
  induction path with
  | done _ => rfl
  | @step rest before middle finish site pc image actual tail ih =>
    change nativeRow (site, before) ++ NativeTrace rest =
      (⟨.fetch, address base site, 4⟩ :: nativeData (site, before)) ++ indexedNativeTrace base rest
    rw [nativeRowSplit, ih]
    change (⟨.fetch, before.pc, 4⟩ :: nativeData (site, before)) ++ indexedNativeTrace base rest = _
    rw [pc]

theorem wrapperAddressInImage {s : Invocation} (entry : Entry s) (site : Site) :
    (wrapperRegion s).contains ⟨address s.code site, 4⟩ := by
  have valid := entry.valid (wrapperRegion s) (by simp [codeRegions])
  have last := site.isLt
  change site.val < 144 at last
  exact containsOffset valid (i := 4 * site.val) (width := 4)
    (by change 4 * site.val + 4 ≤ 576; omega) (by decide)

private theorem wrapperPCIsNative {s : Invocation} (entry : Entry s) {pc : Addr}
    (current : (wrapperRegion s).contains ⟨pc, 1⟩) : crcPC s.code pc = false := by
  unfold crcPC
  apply decide_eq_false
  rintro ⟨lo, hi⟩
  have there : (checksumRegion s).contains ⟨pc, 1⟩ := by
    change (crcBase s.code).toNat ≤ pc.toNat ∧ pc.toNat + 1 ≤ (crcBase s.code).toNat + 80
    exact ⟨lo, by omega⟩
  have all := entry.codeSeparate
  change [wrapperRegion s, readerRegion s, blockRegion s, checksumRegion s].Pairwise _ at all
  have apart := (List.pairwise_cons.mp all).1 (checksumRegion s) (by simp)
  exact regionPointDisjoint apart current there

theorem wrapperNativeTrace {s : Invocation} (entry : Entry s)
    {rows : List Row} {before after : State} (path : WrapperSteps s.code rows before after) :
    rows.flatMap (rowAccess s.code) = NativeTrace rows := by
  induction path with
  | done _ => rfl
  | @step rest before middle after site location image actual continuation ih =>
    have width := wrapperAddressInImage entry site
    rw [← location] at width
    have point : (wrapperRegion s).contains ⟨before.pc, 1⟩ := by
      have h : before.pc.toNat + 4 ≤ (wrapperRegion s).base.toNat + (wrapperRegion s).size := width.2
      exact ⟨width.1, show before.pc.toNat + 1 ≤ _ by omega⟩
    have route := wrapperPCIsNative entry point
    have same : observeAccess s.code before = nativeAccess before := by
      funext op
      simp only [observeAccess, route, Bool.false_eq_true, ite_false]
    simp only [List.flatMap_cons, NativeTrace, rowAccess, nativeRow, same] at ih ⊢
    rw [ih]

theorem wrapperNativePath {s : Invocation} (entry : Entry s)
    {rows : List Row} {before after : State} (path : WrapperSteps s.code rows before after) :
    ActualPath s rows.length (NativeTrace rows) before after :=
  wrapperNativeTrace entry path ▸ wrapperPath entry path

end Snappy.FrameUncompress.ARM64

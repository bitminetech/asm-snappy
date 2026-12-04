import SnappyProofs.FrameUncompress.ARM64Published
import SnappyProofs.FrameUncompress.ARM64ScalarRows

namespace Snappy.FrameUncompress.ARM64

open Arm64
open Snappy.UncompressBlock.ARM64 (Access)

set_option maxRecDepth 22000
set_option maxHeartbeats 6400000

def publicationTrace (base output consumed : Addr) : List Access :=
  sequentialFetch base [117] ++ [⟨.write, consumed, 8⟩] ++ sequentialFetch base [118, 119] ++
    [⟨.write, output + 8#64, 8⟩, ⟨.write, output + 16#64, 8⟩] ++ sequentialFetch base [120, 121]

set_option linter.unusedSimpArgs false in
theorem publicationTraceActual {base : Addr} {s : State}
    (path : WrapperSteps base (publicationRows s) s (published base s)) :
    NativeTrace (publicationRows s) = publicationTrace base (s.readReg64 .x22) (s.readReg64 .x23) := by
  have first : decoded ⟨117, by decide⟩ = some (.str .X64 .x24 (.Offset .x23 0)) := by decide +kernel
  have second : decoded ⟨119, by decide⟩ = some (.stp .W64 .x9 .x21 (.Offset .x22 8)) := by decide +kernel
  have H118 (cpu : State) : nativeData (⟨118, by decide⟩, cpu) = [] := by
    have pure : (decoded ⟨118, by decide⟩).any noData = true := by decide +kernel
    rw [nativeData, nativeNoData (⟨118, by decide⟩, cpu) pure]
    rfl
  have H120 (cpu : State) : nativeData (⟨120, by decide⟩, cpu) = [] := by
    have pure : (decoded ⟨120, by decide⟩).any noData = true := by decide +kernel
    rw [nativeData, nativeNoData (⟨120, by decide⟩, cpu) pure]
    rfl
  have H121 (cpu : State) : nativeData (⟨121, by decide⟩, cpu) = [] := by
    have pure : (decoded ⟨121, by decide⟩).any noData = true := by decide +kernel
    rw [nativeData, nativeNoData (⟨121, by decide⟩, cpu) pure]
    rfl
  have wide : (RegWidth.W64 == RegWidth.W32) = false := by decide
  have output : (offsetReady (consumedStored s)).readReg64 .x22 = s.readReg64 .x22 := by
    simp [offsetReady, consumedStored, State.readReg64, State.writeReg64, RegFile.read, RegFile.write,
      State.setMem, State.advancePC]
  have report : s.readReg64 .x23 + (0 : Addr) = s.readReg64 .x23 := BitVec.add_zero _
  rw [indexedNativeTraceActual path]
  simp only [indexedNativeTrace, publicationRows, List.flatMap_cons, List.flatMap_nil, H118, H120, H121]
  simp only [nativeData, nativeRow, first, second, Option.map_some, Option.getD_some, nativeAccess,
    Snappy.UncompressBlock.ARM64.instructionAccess, evalAddrMode, MemWidth.bytes, wide, Bool.false_eq_true, ite_false,
    output, report, BitVec.add_assoc, List.drop_succ_cons, List.drop_zero,
    List.cons_append, List.nil_append, List.append_nil, publicationTrace, sequentialFetch, List.map_cons, List.map_nil, address] <;> rfl

theorem publicationTraceGrants {origin : Invocation} {s : State}
    (layout : HeaderValues origin.output origin.consumed s)
    (report : (consumedRegion origin).contains ⟨origin.consumed, 8⟩)
    (offset : (outputRegion origin).contains ⟨origin.output + 8#64, 8⟩)
    (count : (outputRegion origin).contains ⟨origin.output + 16#64, 8⟩)
    (path : WrapperSteps origin.code (publicationRows s) s (published origin.code s)) :
    NativeGrants origin (publicationRows s) := by
  unfold NativeGrants
  rw [publicationTraceActual path, layout.output, layout.reported, publicationTrace]
  have write {address : Addr} {region : Snappy.ReadLength.ARM64.Region}
      (declared : region ∈ mutableRegions origin) (within : region.contains ⟨address, 8⟩) :
      DataGrants origin [⟨.write, address, 8⟩] := by
    intro event found
    obtain rfl := List.mem_singleton.mp found
    constructor
    · intro impossible
      cases impossible
    · intro _
      exact ⟨region, declared, within⟩
  have reportOwned := write (by simp [mutableRegions]) report
  have descriptorOwned := (write (by simp [mutableRegions]) offset).append (write (by simp [mutableRegions]) count)
  exact ((((DataGrants.fetch _ _).append reportOwned).append (DataGrants.fetch _ _)).append descriptorOwned).append
    (DataGrants.fetch _ _)

end Snappy.FrameUncompress.ARM64

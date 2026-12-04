import SnappyProofs.FrameUncompress.ARM64DataSetup
import SnappyProofs.FrameUncompress.ARM64ScalarRows

namespace Snappy.FrameUncompress.ARM64

open Arm64
open Snappy.UncompressBlock.ARM64 (Access)

set_option maxRecDepth 22000
set_option maxHeartbeats 6800000

def preparedDataTrace (base input stack : Addr) : List Access :=
  sequentialFetch base [48] ++ [⟨.read, input, 4⟩] ++
    sequentialFetch base [49] ++ [⟨.write, stack + 128#64, 8⟩] ++ sequentialFetch base [50, 51, 52]

set_option linter.unusedSimpArgs false in
theorem preparedDataTraceActual {base : Addr} {s : State}
    (path : WrapperSteps base (prepareDataRows s) s (dataPrepared base s)) :
    NativeTrace (prepareDataRows s) = preparedDataTrace base (s.readReg64 .x12) s.sp := by
  have load : decoded ⟨48, by decide⟩ = some (.ldr .W32 .W32 false .x13 (.PostIndex .x12 4)) := by decide +kernel
  have store : decoded ⟨49, by decide⟩ = some (.str .X64 .x13 (.Offset .sp 128)) := by decide +kernel
  have H50 (x : State) : nativeData (⟨50, by decide⟩, x) = [] := by
    have pure : (decoded ⟨50, by decide⟩).any noData = true := by decide +kernel
    rw [nativeData, nativeNoData (⟨50, by decide⟩, x) pure]
    rfl
  have H51 (x : State) : nativeData (⟨51, by decide⟩, x) = [] := by
    have pure : (decoded ⟨51, by decide⟩).any noData = true := by decide +kernel
    rw [nativeData, nativeNoData (⟨51, by decide⟩, x) pure]
    rfl
  have H52 (x : State) : nativeData (⟨52, by decide⟩, x) = [] := by
    have pure : (decoded ⟨52, by decide⟩).any noData = true := by decide +kernel
    rw [nativeData, nativeNoData (⟨52, by decide⟩, x) pure]
    rfl
  have sp : (checksumLoaded s).sp = s.sp := rfl
  rw [indexedNativeTraceActual path]
  simp only [indexedNativeTrace, prepareDataRows, List.flatMap_cons, List.flatMap_nil, H50, H51, H52,
    nativeData, nativeRow, load, store, Option.map_some, Option.getD_some, nativeAccess,
    Snappy.UncompressBlock.ARM64.instructionAccess, evalAddrMode, State.readReg64, MemWidth.bytes, sp,
    List.drop_succ_cons, List.drop_zero, List.cons_append, List.nil_append, List.append_nil,
    preparedDataTrace, sequentialFetch, List.map_cons, List.map_nil, address]
  rfl

theorem preparedDataOwned {origin : Invocation} {s : State} (entry : Entry origin)
    (path : WrapperSteps origin.code (prepareDataRows s) s (dataPrepared origin.code s))
    (src : (dataRegion origin).contains ⟨s.readReg64 .x12, 4⟩)
    (dst : (frameRegion origin).contains ⟨s.sp + 128#64, 8⟩)
    (earlier : List Access) : Owned origin earlier (NativeTrace (prepareDataRows s)) := by
  apply nativeGrantsOwned entry path _ earlier
  unfold NativeGrants
  rw [preparedDataTraceActual path]
  have reading : DataGrants origin [⟨.read, s.readReg64 .x12, 4⟩] := by
    intro event live
    obtain rfl := List.mem_singleton.mp live
    constructor
    · intro _
      exact .inl ⟨dataRegion origin, by simp [borrowedRegions], src⟩
    · intro impossible
      cases impossible
  have writing : DataGrants origin [⟨.write, s.sp + 128#64, 8⟩] := by
    intro event live
    obtain rfl := List.mem_singleton.mp live
    constructor
    · intro impossible
      cases impossible
    · intro _
      exact ⟨frameRegion origin, by simp [mutableRegions], dst⟩
  exact ((((DataGrants.fetch _ [48]).append reading).append (DataGrants.fetch _ [49])).append writing).append
    (DataGrants.fetch _ [50, 51, 52])

def dataBodyTrace (origin : Invocation) (used size : Nat) : List Access :=
  sequentialFetch origin.code [46, 47] ++ if size < 4 then [] else
    preparedDataTrace origin.code (origin.data + BitVec.ofNat 64 (used + 4)) (frameRegion origin).base

end Snappy.FrameUncompress.ARM64

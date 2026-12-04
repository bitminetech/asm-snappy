import SnappyProofs.FrameUncompress.ARM64ReaderOwnership
import SnappyProofs.FrameUncompress.ARM64LocalTrace
import SnappyProofs.FrameUncompress.ARM64ScalarRows

namespace Snappy.FrameUncompress.ARM64

open Arm64
open Snappy.ReadLength.ARM64 (CallState Event callFootprint)
open Snappy.UncompressBlock.ARM64 (Access)

set_option maxRecDepth 22000
set_option maxHeartbeats 6900000

def readerSetupSchedule : List (Nat × List LocalAccess) :=
  [(71, [⟨.write, 96, 8⟩, ⟨.write, 104, 8⟩]), (72, []), (73, []), (74, [])]

def readerLoadSchedule : List (Nat × List LocalAccess) := [(76, [⟨.read, 112, 8⟩, ⟨.read, 120, 8⟩])]

set_option linter.unusedSimpArgs false in
theorem readerSetupTraceActual {base : Addr} {s : State}
    (path : WrapperSteps base (readerEntryRows s) s (readerState base s)) :
    NativeTrace (readerEntryRows s) = localTrace base s.sp readerSetupSchedule := by
  have store : decoded ⟨71, by decide⟩ = some (.stp .W64 .x12 .x14 (.Offset .sp 96)) := by decide +kernel
  have H72 (x : State) : nativeData (⟨72, by decide⟩, x) = [] := by
    have pure : (decoded ⟨72, by decide⟩).any noData = true := by decide +kernel
    rw [nativeData, nativeNoData (⟨72, by decide⟩, x) pure]
    rfl
  have H73 (x : State) : nativeData (⟨73, by decide⟩, x) = [] := by
    have pure : (decoded ⟨73, by decide⟩).any noData = true := by decide +kernel
    rw [nativeData, nativeNoData (⟨73, by decide⟩, x) pure]
    rfl
  have H74 (x : State) : nativeData (⟨74, by decide⟩, x) = [] := by
    have pure : (decoded ⟨74, by decide⟩).any noData = true := by decide +kernel
    rw [nativeData, nativeNoData (⟨74, by decide⟩, x) pure]
    rfl
  have wide : (RegWidth.W64 == RegWidth.W32) = false := by decide
  rw [indexedNativeTraceActual path]
  simp only [indexedNativeTrace, readerEntryRows, List.flatMap_cons, List.flatMap_nil, H72, H73, H74,
    nativeData, nativeRow, store, Option.map_some, Option.getD_some, nativeAccess, wide, ite_false,
    evalAddrMode, State.readReg64, List.drop_succ_cons, List.drop_zero,
    List.cons_append, List.nil_append, List.append_nil, localTrace, readerSetupSchedule,
    LocalAccess.atStack, List.map_cons, List.map_nil, address, BitVec.add_assoc]
  rfl

theorem readerInvocationOwned {origin : Invocation} {s : State} {pos : Nat} {final : CallState}
    {events : List Event} {trace : List Access} (entry : Entry origin) (slice : ReaderSlice origin s pos)
    (replay : ReaderReplay origin s (readChunkBytes origin pos (s.readReg64 .x14).toNat) final trace events)
    (footprint : callFootprint (readerInvocation origin.code s
      (readChunkBytes origin pos (s.readReg64 .x14).toNat)) final events) :
    ∀ earlier, Owned origin earlier trace := by
  intro earlier
  rw [replay.observed]
  have setup : NativeGrants origin (readerEntryRows s) := by
    apply localTraceGrants entry (liveFrameBase entry slice.frame) (readerSetupTraceActual replay.setup)
    intro site registered access within
    simp only [readerSetupSchedule, List.mem_cons, List.not_mem_nil, or_false] at registered
    rcases registered with rfl | rfl | rfl | rfl <;>
      simp only [List.mem_cons, List.not_mem_nil, or_false] at within
    rcases within with rfl | rfl <;> decide
  exact (nativeGrantsOwned entry replay.setup setup earlier).join (readerEventsOwned entry slice footprint.1 _)

set_option linter.unusedSimpArgs false in
theorem readerLoadTraceActual {base : Addr} {s : State}
    (path : WrapperSteps base [(⟨76, by decide⟩, s)] s (loadDecodedPreamble s)) :
    NativeTrace [(⟨76, by decide⟩, s)] = localTrace base s.sp readerLoadSchedule := by
  have load : decoded ⟨76, by decide⟩ = some (.ldp .W64 false .x4 .x5 (.Offset .sp 112)) := by decide +kernel
  have wide : (RegWidth.W64 == RegWidth.W32) = false := by decide
  rw [indexedNativeTraceActual path]
  simp only [indexedNativeTrace, List.flatMap_cons, List.flatMap_nil, nativeData, nativeRow,
    load, Option.map_some, Option.getD_some, nativeAccess, Snappy.UncompressBlock.ARM64.instructionAccess,
    wide, Bool.false_or, ite_false, evalAddrMode, State.readReg64, List.drop_succ_cons, List.drop_zero,
    List.cons_append, List.nil_append, List.append_nil, localTrace, readerLoadSchedule, LocalAccess.atStack,
    List.map_cons, List.map_nil, address, BitVec.add_assoc]
  rfl

theorem readerLoadOwned {origin : Invocation} {s : State} (entry : Entry origin) (frame : FrameReady origin s)
    (path : WrapperSteps origin.code [(⟨76, by decide⟩, s)] s (loadDecodedPreamble s)) (earlier : List Access) :
    Owned origin earlier (NativeTrace [(⟨76, by decide⟩, s)]) := by
  apply nativeGrantsOwned entry path _ earlier
  apply localTraceGrants entry (liveFrameBase entry frame) (readerLoadTraceActual path)
  intro site registered access within
  obtain rfl := List.mem_singleton.mp registered
  simp only [List.mem_cons, List.not_mem_nil, or_false] at within
  rcases within with rfl | rfl <;> decide

end Snappy.FrameUncompress.ARM64

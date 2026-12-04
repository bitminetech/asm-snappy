import SnappyProofs.FrameUncompress.ARM64BlockInvoke
import SnappyProofs.FrameUncompress.ARM64BlockOwnership
import SnappyProofs.FrameUncompress.ARM64BlockWrites
import SnappyProofs.FrameUncompress.ARM64LocalTrace
import SnappyProofs.FrameUncompress.ARM64ScalarRows
import SnappyProofs.FrameUncompress.ARM64RawPayload

namespace Snappy.FrameUncompress.ARM64

open Arm64
open Snappy.UncompressBlock.ARM64 (Access OwnedTrace OutputByte completed_stores_output)

set_option maxRecDepth 22000
set_option maxHeartbeats 7500000

def blockSetupSchedule : List (Nat × List LocalAccess) :=
  [(82, [⟨.read, 96, 8⟩, ⟨.read, 104, 8⟩]), (83, []), (84, []),
    (85, [⟨.write, 96, 8⟩, ⟨.write, 104, 8⟩]), (86, []),
    (87, [⟨.write, 112, 8⟩, ⟨.write, 120, 8⟩]), (88, []), (89, []), (90, [])]

private theorem emptyData (site : Site) (s : State) (check : (decoded site).any noData = true) :
    nativeData (site, s) = [] := by rw [nativeData, nativeNoData (site, s) check]; rfl

set_option linter.unusedSimpArgs false in
theorem blockSetupTraceActual {base : Addr} {s : State}
    (setup : WrapperSteps base (blockSetupRows s) s (blockState base s)) :
    NativeTrace (blockSetupRows s) = localTrace base s.sp blockSetupSchedule := by
  have H82 : decoded ⟨82, by decide⟩ = some (.ldp .W64 false .x2 .x3 (.Offset .sp 96)) := by decide +kernel
  have H85 : decoded ⟨85, by decide⟩ = some (.stp .W64 .x2 .x3 (.Offset .sp 96)) := by decide +kernel
  have H87 : decoded ⟨87, by decide⟩ = some (.stp .W64 .x9 .x4 (.Offset .sp 112)) := by decide +kernel
  have H83 (x : State) : nativeData (⟨83, by decide⟩, x) = [] := emptyData _ x (by decide +kernel)
  have H84 (x : State) : nativeData (⟨84, by decide⟩, x) = [] := emptyData _ x (by decide +kernel)
  have H86 (x : State) : nativeData (⟨86, by decide⟩, x) = [] := emptyData _ x (by decide +kernel)
  have H88 (x : State) : nativeData (⟨88, by decide⟩, x) = [] := emptyData _ x (by decide +kernel)
  have H89 (x : State) : nativeData (⟨89, by decide⟩, x) = [] := emptyData _ x (by decide +kernel)
  have H90 (x : State) : nativeData (⟨90, by decide⟩, x) = [] := emptyData _ x (by decide +kernel)
  have local85 : (shrinkBlockInput (skipBlockPreamble (pullBlockInput s))).sp = s.sp := rfl
  have local87 : (setBlockOutput (saveBlockInput (shrinkBlockInput (skipBlockPreamble (pullBlockInput s))))).sp = s.sp := rfl
  have wide : (RegWidth.W64 == RegWidth.W32) = false := by decide
  rw [indexedNativeTraceActual setup]
  simp only [indexedNativeTrace, blockSetupRows, List.flatMap_cons, List.flatMap_nil, H83, H84, H86, H88, H89, H90,
    nativeData, nativeRow, H82, H85, H87, Option.map_some, Option.getD_some, nativeAccess,
    Snappy.UncompressBlock.ARM64.instructionAccess, evalAddrMode, State.readReg64, wide,
    Bool.false_or, ite_false, local85, local87, List.drop_succ_cons, List.drop_zero,
    List.cons_append, List.nil_append, List.append_nil, localTrace, blockSetupSchedule,
    LocalAccess.atStack, List.map_cons, List.map_nil, address]
  simp only [BitVec.add_assoc]
  rfl

private theorem blockSetupGrants {origin : Invocation} {s : State} (entry : Entry origin)
    (frame : FrameReady origin s) (replay : WrapperSteps origin.code (blockSetupRows s) s (blockState origin.code s)) :
    NativeGrants origin (blockSetupRows s) := by
  apply localTraceGrants entry (liveFrameBase entry frame) (blockSetupTraceActual replay)
  intro site registered access found
  simp only [blockSetupSchedule, List.mem_cons, List.not_mem_nil, or_false] at registered
  rcases registered with h | h | h | h | h | h | h | h | h <;> subst site <;>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at found
  all_goals rcases found with rfl | rfl <;> decide

theorem blockInvocationOwned {origin : Invocation} {s final : State} {p n previous produced : Nat}
    {trace blockTrace earlier : List Access} (entry : Entry origin) (parts : BlockSlices origin s p n previous produced)
    (replay : BlockReplay origin s final trace blockTrace)
    (blockOwns : OwnedTrace (blockState origin.code s) [] blockTrace) : Owned origin earlier trace := by
  rw [replay.observed]
  apply (nativeGrantsOwned entry replay.setup (blockSetupGrants entry parts.frame replay.setup) earlier).join
  have owned := blockPathOwned entry parts blockOwns
  simpa only [List.append_nil] using owned.prepend (earlier ++ NativeTrace (blockSetupRows s))

theorem blockInvocationStores {origin : Invocation} {s final : State} {p n previous produced : Nat}
    {trace blockTrace : List Access} {chunk : ByteArray} (parts : BlockSlices origin s p n previous produced)
    (replay : BlockReplay origin s final trace blockTrace) (successful : final.readReg64 .x0 = 0#64)
    (size : chunk.size = produced) : StoresChunk origin (24 + previous) chunk trace := by
  obtain ⟨_, ran⟩ := replay.completed
  have stored := completed_stores_output replay.input ran successful
  intro i within
  have layout := blockLayout origin.code s
  have location : OutputByte (blockState origin.code s) (origin.output + BitVec.ofNat 64 (24 + previous + i)) := by
    refine ⟨i, ?_, ?_⟩
    · change i < Snappy.UncompressBlock.ARM64.outputSize (blockState origin.code s)
      rw [layout.outputSize, parts.destinationSize, ← size]
      exact within
    · change _ = Snappy.UncompressBlock.ARM64.outputBase (blockState origin.code s) + BitVec.ofNat 64 i
      rw [layout.outputBase, parts.destination, BitVec.ofNat_add, BitVec.add_assoc]
  obtain ⟨w, found, kind, live⟩ := stored _ location
  rw [replay.observed]
  exact ⟨w, List.mem_append_right _ found, kind, live⟩

end Snappy.FrameUncompress.ARM64

import SnappyProofs.FrameUncompress.ARM64Return
import SnappyProofs.FrameUncompress.ARM64LocalTrace
import SnappyProofs.FrameUncompress.ARM64ScalarRows

namespace Snappy.FrameUncompress.ARM64

open Arm64
open Snappy.GetUncompressedLength.ARM64 (saveSites SaveSite restorePreserved pullPair)
open Snappy.UncompressBlock.ARM64 (Access)

set_option maxRecDepth 23000
set_option maxHeartbeats 7000000

private def loadSlot (n : Nat) : LocalAccess := ⟨.read, n, 8⟩

def returnSchedule : List (Nat × List LocalAccess) :=
  [(137, [loadSlot 80, loadSlot 88]), (138, [loadSlot 64, loadSlot 72]),
    (139, [loadSlot 48, loadSlot 56]), (140, [loadSlot 32, loadSlot 40]),
    (141, [loadSlot 16, loadSlot 24]), (142, [loadSlot 0, loadSlot 8]), (143, [])]

private theorem pairData {s : State} {site : Site} {x y : Reg} (offset : Nat)
    (op : decoded site = some (.ldp .W64 false x y (.Offset .sp (BitVec.ofNat 64 offset)))) :
    nativeData (site, s) = [(loadSlot offset).atStack s.sp, (loadSlot (offset + 8)).atStack s.sp] := by
  have wide : (RegWidth.W64 == RegWidth.W32) = false := by decide
  simp only [nativeData, nativeRow, op, Option.map_some, Option.getD_some, nativeAccess,
    Snappy.UncompressBlock.ARM64.instructionAccess, evalAddrMode, State.readReg64, wide, Bool.false_or, Bool.false_eq_true, ite_false,
    List.drop_succ_cons, List.drop_zero, loadSlot, LocalAccess.atStack, BitVec.ofNat_add, BitVec.add_assoc]

set_option linter.unusedSimpArgs false in
theorem returnTraceActual {base : Addr} {s : State} (path : WrapperSteps base (returnRows s) s (returned s)) :
    NativeTrace (returnRows s) = localTrace base s.sp returnSchedule := by
  have H137 (cpu : State) : nativeData (⟨137, by decide⟩, cpu) =
      [(loadSlot 80).atStack cpu.sp, (loadSlot 88).atStack cpu.sp] := by
    exact pairData (x := .x27) (y := .x28) 80 (by decide +kernel)
  have H138 (cpu : State) : nativeData (⟨138, by decide⟩, cpu) =
      [(loadSlot 64).atStack cpu.sp, (loadSlot 72).atStack cpu.sp] := by
    exact pairData (x := .x25) (y := .x26) 64 (by decide +kernel)
  have H139 (cpu : State) : nativeData (⟨139, by decide⟩, cpu) =
      [(loadSlot 48).atStack cpu.sp, (loadSlot 56).atStack cpu.sp] := by
    exact pairData (x := .x23) (y := .x24) 48 (by decide +kernel)
  have H140 (cpu : State) : nativeData (⟨140, by decide⟩, cpu) =
      [(loadSlot 32).atStack cpu.sp, (loadSlot 40).atStack cpu.sp] := by
    exact pairData (x := .x21) (y := .x22) 32 (by decide +kernel)
  have H141 (cpu : State) : nativeData (⟨141, by decide⟩, cpu) =
      [(loadSlot 16).atStack cpu.sp, (loadSlot 24).atStack cpu.sp] := by
    exact pairData (x := .x19) (y := .x20) 16 (by decide +kernel)
  have H142 (cpu : State) : nativeData (⟨142, by decide⟩, cpu) =
      [(loadSlot 0).atStack cpu.sp, (loadSlot 8).atStack cpu.sp] := by
    have op : decoded ⟨142, by decide⟩ = some (.ldp .W64 false .x29 .lr (.PostIndex .sp 144)) := by decide +kernel
    have wide : (RegWidth.W64 == RegWidth.W32) = false := by decide
    simp only [nativeData, nativeRow, op, Option.map_some, Option.getD_some, nativeAccess,
      Snappy.UncompressBlock.ARM64.instructionAccess, evalAddrMode, State.readReg64, wide, Bool.false_or, ite_false,
      List.drop_succ_cons, List.drop_zero, loadSlot, LocalAccess.atStack, BitVec.add_zero] <;> rfl
  have H143 (cpu : State) : nativeData (⟨143, by decide⟩, cpu) = [] := by
    rw [nativeData, nativeNoData (⟨143, by decide⟩, cpu) (show (decoded ⟨143, by decide⟩).any noData = true from by decide +kernel)]
    rfl
  rw [indexedNativeTraceActual path]
  simp only [indexedNativeTrace, returnRows, restoreRows, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
    H137, H138, H139, H140, H141, H142, H143, List.cons_append, List.nil_append, List.append_nil,
    localTrace, returnSchedule, List.map_cons, List.map_nil, address] <;> rfl

theorem returnGrants {origin : Invocation} {s : State} (entry : Entry origin)
    (stack : s.sp = (frameRegion origin).base) (path : WrapperSteps origin.code (returnRows s) s (returned s)) :
    NativeGrants origin (returnRows s) := by
  apply localTraceGrants entry stack (returnTraceActual path)
  intro site registered access occurs
  simp only [returnSchedule, List.mem_cons, List.not_mem_nil, or_false] at registered
  rcases registered with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at occurs
  all_goals rcases occurs with rfl | rfl <;> decide

end Snappy.FrameUncompress.ARM64

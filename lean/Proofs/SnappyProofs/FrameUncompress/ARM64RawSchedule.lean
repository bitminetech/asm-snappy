import SnappyProofs.FrameUncompress.ARM64RawInvariant
import SnappyProofs.FrameUncompress.ARM64ScalarRows

namespace Snappy.FrameUncompress.ARM64

open Arm64
open Snappy.UncompressBlock.ARM64 (Access)

set_option maxRecDepth 20000
set_option maxHeartbeats 6500000

def rawTransferTrace (code source output : Addr) (wide : Bool) : List Access :=
  let first := if wide then 61 else 66
  sequentialFetch code [first] ++
    [⟨.read, source, transferBytes wide⟩] ++
    sequentialFetch code [first + 1] ++
    [⟨.write, output, transferBytes wide⟩] ++
    sequentialFetch code [first + 2, first + 3]

def rawTailTrace (base source target : Addr) (done : Nat) : Nat → List Access
  | 0 => sequentialFetch base [65]
  | remaining + 1 => sequentialFetch base [65] ++
      (rawTransferTrace base (source + BitVec.ofNat 64 done) (target + BitVec.ofNat 64 done) false ++
        rawTailTrace base source target (done + 1) remaining)

def rawWideTrace (base source target : Addr) (done remaining : Nat) : List Access :=
  sequentialFetch base [59, 60] ++
    if remaining < 8 then rawTailTrace base source target done remaining else
      rawTransferTrace base (source + BitVec.ofNat 64 done) (target + BitVec.ofNat 64 done) true ++
        rawWideTrace base source target (done + 8) (remaining - 8)
termination_by remaining
decreasing_by omega

theorem nativeTraceAppend (a b : List Row) : NativeTrace (a ++ b) = NativeTrace a ++ NativeTrace b :=
  List.flatMap_append

theorem rawCheckWideTrace {base : Addr} {s : State}
    (replay : WrapperSteps base (wideCheckRows s) s (wideCheck base s)) :
    NativeTrace (wideCheckRows s) = sequentialFetch base [59, 60] := by
  apply checkedSitesTrace replay
  intro row placed
  simp only [wideCheckRows, List.mem_cons, List.not_mem_nil, or_false] at placed
  rcases placed with rfl | rfl
  · change (decoded ⟨59, by decide⟩).any noData = true
    decide +kernel
  · change (decoded ⟨60, by decide⟩).any noData = true
    decide +kernel

set_option linter.unusedSimpArgs false in
theorem rawTransferTraceActual {base : Addr} {s : State} {wide : Bool}
    (replay : WrapperSteps base (copyCycleRows wide s) s (copiedOnce base wide s)) :
    NativeTrace (copyCycleRows wide s) = rawTransferTrace base (s.readReg64 .x12) (s.readReg64 .x9) wide := by
  obtain ⟨load, store⟩ := transferDecode wide
  have slowSub (x : State) : nativeData (⟨68, by decide⟩, x) = [] := by
    rw [nativeData, nativeNoData (⟨68, by decide⟩, x) (by change (decoded ⟨68, by decide⟩).any noData = true; decide +kernel)]
    rfl
  have slowB (x : State) : nativeData (⟨69, by decide⟩, x) = [] := by
    rw [nativeData, nativeNoData (⟨69, by decide⟩, x) (by change (decoded ⟨69, by decide⟩).any noData = true; decide +kernel)]
    rfl
  have fastSub (x : State) : nativeData (⟨63, by decide⟩, x) = [] := by
    rw [nativeData, nativeNoData (⟨63, by decide⟩, x) (by change (decoded ⟨63, by decide⟩).any noData = true; decide +kernel)]
    rfl
  have fastB (x : State) : nativeData (⟨64, by decide⟩, x) = [] := by
    rw [nativeData, nativeNoData (⟨64, by decide⟩, x) (by change (decoded ⟨64, by decide⟩).any noData = true; decide +kernel)]
    rfl
  rw [indexedNativeTraceActual replay]
  cases wide <;>
    simp only [indexedNativeTrace, copyCycleRows, List.flatMap_cons, List.flatMap_nil, copySubtractSite, copyRepeatSite,
      slowSub, slowB, fastSub, fastB, Bool.false_eq_true, ite_false, ite_true, nativeData, nativeRow, load, store,
      Option.map_some, Option.getD_some, nativeAccess, Snappy.UncompressBlock.ARM64.instructionAccess, evalAddrMode,
      transferLoad, transferStore, transferBytes, transferSize, MemWidth.bytes, List.drop_succ_cons, List.drop_zero,
      List.cons_append, List.nil_append, List.append_nil, rawTransferTrace, sequentialFetch, List.map_cons, List.map_nil,
      address, fetchedTransfer, State.readReg64, State.writeReg64, State.advancePC, RegFile.read, RegFile.write]
  all_goals rfl

end Snappy.FrameUncompress.ARM64

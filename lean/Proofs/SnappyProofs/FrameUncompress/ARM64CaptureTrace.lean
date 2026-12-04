import SnappyProofs.FrameUncompress.ARM64Arguments
import SnappyProofs.FrameUncompress.ARM64EntryPrefix
import SnappyProofs.FrameUncompress.ARM64ScalarRows

namespace Snappy.FrameUncompress.ARM64

open Arm64
open Snappy.ReadLength.ARM64 (Region containsOffset)
open Snappy.UncompressBlock.ARM64 (Access)

set_option maxRecDepth 23000
set_option maxHeartbeats 7300000

private def fetched (base : Addr) (site : Nat) : Access :=
  ⟨.fetch, base + BitVec.ofNat 64 (4 * site), 4⟩

private def readWord (base : Addr) : Access := ⟨.read, base, 8⟩

def captureTrace (base input wanted output : Addr) : List Access :=
  [fetched base 7, readWord (input + 8#64), fetched base 8, fetched base 9, readWord (input + 16#64),
    fetched base 10, readWord wanted, fetched base 11, fetched base 12, fetched base 13, readWord output]

private theorem captureLoad {site : Site} {reg target : Reg} {offset : Addr} (cpu : State)
    (op : decoded site = some (.ldr .W64 .X64 false target (.Offset reg offset))) :
    nativeData (site, cpu) = [readWord (cpu.readReg64 reg + offset)] := by
  simp only [nativeData, nativeRow, op, Option.map_some, Option.getD_some, nativeAccess,
    Snappy.UncompressBlock.ARM64.instructionAccess, evalAddrMode, MemWidth.bytes,
    List.drop_succ_cons, List.drop_zero, readWord] <;> rfl

private theorem pureData {site : Site} (cpu : State) (op : (decoded site).any noData = true) :
    nativeData (site, cpu) = [] := by
  rw [nativeData, nativeNoData (site, cpu) op]
  rfl

set_option linter.unusedSimpArgs false in
theorem captureTraceActual {base : Addr} {cpu : State}
    (path : WrapperSteps base (captureRows cpu) cpu (captureArguments cpu)) :
    NativeTrace (captureRows cpu) = captureTrace base (cpu.readReg64 .x0) (cpu.readReg64 .x1) (cpu.readReg64 .x2) := by
  have H7 (s : State) : nativeData (⟨7, by decide⟩, s) = [readWord (s.readReg64 .x0 + 8#64)] := by
    apply captureLoad (target := .x9)
    decide +kernel
  have H9 (s : State) : nativeData (⟨9, by decide⟩, s) = [readWord (s.readReg64 .x0 + 16#64)] := by
    apply captureLoad (target := .x20)
    decide +kernel
  have H10 (s : State) : nativeData (⟨10, by decide⟩, s) = [readWord (s.readReg64 .x1 + 0#64)] := by
    apply captureLoad (target := .x21)
    decide +kernel
  have H13 (s : State) : nativeData (⟨13, by decide⟩, s) = [readWord (s.readReg64 .x22 + 0#64)] := by
    apply captureLoad (target := .x9)
    decide +kernel
  have H8 (s : State) : nativeData (⟨8, by decide⟩, s) = [] := by
    exact pureData s (show (decoded ⟨8, by decide⟩).any noData = true from by decide +kernel)
  have H11 (s : State) : nativeData (⟨11, by decide⟩, s) = [] := by
    exact pureData s (show (decoded ⟨11, by decide⟩).any noData = true from by decide +kernel)
  have H12 (s : State) : nativeData (⟨12, by decide⟩, s) = [] := by
    exact pureData s (show (decoded ⟨12, by decide⟩).any noData = true from by decide +kernel)
  rw [indexedNativeTraceActual path]
  simp only [indexedNativeTrace, captureRows, List.flatMap_cons, List.flatMap_nil, H7, H8, H9, H10, H11, H12, H13]
  simp only [List.cons_append, List.nil_append, List.append_nil, captureTrace, fetched, address, readWord,
    State.advancePC, State.writeReg64, State.readReg64, RegFile.write, RegFile.read, BitVec.add_zero] <;> rfl

theorem capturedTraceActual {origin : Invocation} (entry : Entry origin)
    (path : WrapperSteps origin.code (captureRows (prologue origin.cpu)) (prologue origin.cpu)
      (captureArguments (prologue origin.cpu))) :
    NativeTrace (captureRows (prologue origin.cpu)) = captureTrace origin.code origin.input origin.wanted origin.output := by
  have projection := (frameStateProjection origin.cpu).2.2.2
  have a : (prologue origin.cpu).readReg64 .x0 = origin.input := (projection 0 (by decide)).trans entry.inputArg
  have b : (prologue origin.cpu).readReg64 .x1 = origin.wanted := (projection 1 (by decide)).trans entry.lengthArg
  have c : (prologue origin.cpu).readReg64 .x2 = origin.output := (projection 2 (by decide)).trans entry.outputArg
  rw [captureTraceActual path, a, b, c]

theorem captureGrants {origin : Invocation} (entry : Entry origin)
    (trace : NativeTrace (captureRows (prologue origin.cpu)) = captureTrace origin.code origin.input origin.wanted origin.output) :
    NativeGrants origin (captureRows (prologue origin.cpu)) := by
  intro event observed
  rw [trace] at observed
  have left (offset : Nat) (fits : offset + 8 ≤ 24) :
      BorrowedAccess origin (readWord (origin.input + BitVec.ofNat 64 offset)) := by
    exact .inl ⟨inputRegion origin, by simp [borrowedRegions],
      containsOffset (entry.valid _ (by simp [borrowedRegions])) (i := offset) fits (by change 0 < 8; decide)⟩
  have middle : BorrowedAccess origin (readWord origin.wanted) := by
    exact .inl ⟨requestedRegion origin, by simp [borrowedRegions], ⟨Nat.le_refl _, Nat.le_refl _⟩⟩
  have right : BorrowedAccess origin (readWord origin.output) := .inr (.inr ⟨Nat.le_refl _, Nat.le_refl _⟩)
  simp only [captureTrace, List.mem_cons, List.not_mem_nil, or_false] at observed
  rcases observed with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (constructor
     · intro kind
       first | (apply left; decide) | exact middle | exact right | cases kind
     · intro impossible
       cases impossible)

end Snappy.FrameUncompress.ARM64

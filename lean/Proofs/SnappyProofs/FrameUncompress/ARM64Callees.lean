import SnappyProofs.FrameUncompress.ARM64BlockSetup
import SnappyProofs.FrameUncompress.ARM64ChecksumSetup
import SnappyProofs.FrameUncompress.ARM64ReaderSetup
import SnappyProofs.UncompressBlock.ARM64Expected

namespace Snappy.FrameUncompress.ARM64

open Arm64
open Snappy.GetUncompressedLength.ARM64 (pullPair restore_pair)

set_option maxRecDepth 22000
set_option maxHeartbeats 6000000

structure CalleeProofs : Prop where
  reader : SnappyProofs.Equal Snappy.ReadLength.ARM64.contract
  block : SnappyProofs.Equal Snappy.UncompressBlock.ARM64.expected
  checksum : SnappyProofs.Equal Snappy.Crc32c.ARM64.expected

def ordinary : Option Instr → Bool
  | some (.system false _) => false
  | some _ => true
  | none => false

theorem ordinaryEval {instruction : Instr} (checked : ordinary (some instruction) = true)
    (first second : Program) (s : State) :
    first.evalInst instruction s = second.evalInst instruction s := by
  cases instruction <;> try rfl
  case system isHalt immediate =>
    cases isHalt
    · contradiction
    · rfl

theorem readerOrdinary : ∀ site : Fin Snappy.ReadLength.Image.arm64Words.length,
    ordinary (decode Snappy.ReadLength.Image.arm64Words[site]) = true := by decide +kernel

theorem blockOrdinary : ∀ site : Fin 95,
    ordinary (Snappy.UncompressBlock.ARM64.decoded site.val) = true := by decide +kernel

private theorem readerSteps {base reader : Addr} {s t : State} {events : List Snappy.ReadLength.ARM64.Event}
    (path : Snappy.ReadLength.ARM64.Path reader events s t) : Steps (program base) s t := by
  induction path with
  | refl _ => exact .refl _
  | @step _ _ before mid _ first _ rest =>
    obtain ⟨site, instruction, _, loaded, decoded, effect, _⟩ := first.instruction
    have running : before.status = .Running := by cases first.actual <;> assumption
    have ordinaryHere := readerOrdinary site
    rw [decoded] at ordinaryHere
    have step := Step.exec (prog := program base) running loaded
    rw [← ordinaryEval ordinaryHere (Snappy.ReadLength.ARM64.program reader) (program base) before,
      ← effect] at step
    exact .step step rest

private theorem blockSteps {base block : Addr} {s t : State} {count : Nat}
    {events : List Snappy.UncompressBlock.ARM64.Access}
    (path : Snappy.UncompressBlock.ARM64.TracedSteps block count events s t) : Steps (program base) s t := by
  induction path with
  | done _ => exact .refl _
  | @step before _ instruction _ _ site running loaded _ rest =>
    obtain ⟨index, inside, _, decoded⟩ := site
    have ordinaryHere := blockOrdinary ⟨index, inside⟩
    change ordinary (Snappy.UncompressBlock.ARM64.decoded index) = true at ordinaryHere
    rw [decoded] at ordinaryHere
    have step := Step.exec (prog := program base) running loaded
    rw [← ordinaryEval ordinaryHere (Snappy.UncompressBlock.ARM64.program block) (program base) before] at step
    exact .step step rest

namespace Reader

open Snappy.ReadLength.ARM64

theorem invoke (verified : CalleeProofs) {base : Addr} {initial : CallState}
    (entry : callEntry initial) :
    ∃ final count events, Steps (Snappy.FrameUncompress.ARM64.program base) initial.cpu final.cpu ∧
      callRuns initial final count events ∧ count ≤ 82 ∧ callReference initial final ∧
      callFootprint initial final events ∧ callABI initial final ∧ callEffects initial final := by
  obtain ⟨final, count, events, path⟩ := verified.reader.terminates _ entry
  obtain ⟨bound, agreement, footprint, abi, effects⟩ := verified.reader.correct entry path
  have machine : Steps (Snappy.FrameUncompress.ARM64.program base) initial.cpu final.cpu :=
    readerSteps path.2.2.2.2
  exact ⟨final, count, events, machine, path, bound, agreement, footprint, abi, effects⟩

end Reader

namespace Block

open Snappy.UncompressBlock.ARM64

theorem invoke (verified : CalleeProofs) {base : Addr} {initial : State}
    (entry : CallEntry initial) :
    ∃ final count events, Steps (Snappy.FrameUncompress.ARM64.program base) initial final ∧
      CompletedRun initial final count events ∧ count ≤ (6 * outputSize initial + 500) * sourceSize initial + 11 ∧
      returnedReference initial final ∧ OwnedTrace initial [] events ∧ CellsUnchangedOutsideOutput initial final ∧
      PreservesAbi initial final ∧ stableState final = stableState initial ∧ PermissionsUnchanged initial final := by
  obtain ⟨final, count, events, path⟩ := verified.block.terminates _ entry
  obtain ⟨bound, agreement, ⟨owned, cells⟩, abi, stable, permissions⟩ := verified.block.correct entry path
  have machine : Steps (Snappy.FrameUncompress.ARM64.program base) initial final :=
    blockSteps path.1
  exact ⟨final, count, events, machine, path, bound, agreement, owned, cells, abi, stable, permissions⟩

end Block

namespace Checksum

open Snappy.Crc32c.ARM64

private theorem transport {base function : Addr} {s t : State}
    (live : Step (Snappy.Crc32c.ARM64.program function) s t) :
    Step (Snappy.FrameUncompress.ARM64.program base) s t := by
  cases live with
  | exec running loaded => exact .exec running loaded
  | halt_unmapped running unmapped nohook => exact .halt_unmapped running unmapped nohook
  | extern _ hook _ _ => cases hook
  | extern_fault _ hook _ => cases hook

theorem fetched {base checksum : Addr} {s t : State} {events : List Event}
    (path : Run checksum events s t) : Steps (Snappy.FrameUncompress.ARM64.program base) s t := by
  induction path with
  | last _ step => exact .step (transport step) (.refl _)
  | next _ step _ rest => exact .step (transport step) rest

theorem invoke (verified : CalleeProofs) {base : Addr} {initial : State} {bytes : ByteArray}
    (entry : CallInput initial bytes) (outside : ∀ a, outputByte initial a → ¬readByteOwned initial a) :
    ∃ final count events, Steps (Snappy.FrameUncompress.ARM64.program base) initial final ∧
      Runs initial final count events ∧ count ≤ 8 * (Snappy.Crc32c.ARM64.count initial).toNat + 14 ∧
      final.readReg64 .x0 = 0 ∧
      final.mem = initial.mem.write64 (output initial)
        ((EthLib.Networking.Snappy.maskedCrc bytes).toBitVec.setWidth 64) ∧
      Footprint initial final events ∧ ABI initial final ∧ Effects initial final := by
  have typed : Snappy.Crc32c.ARM64.Entry initial := ⟨⟨bytes, entry⟩, outside⟩
  obtain ⟨final, steps, events, path⟩ := verified.checksum.terminates _ typed
  obtain ⟨bound, ⟨status, digest⟩, footprint, abi, effects⟩ := verified.checksum.correct typed path
  exact ⟨final, steps, events, fetched path.2, path, bound, status, digest bytes entry, footprint, abi, effects⟩

end Checksum

def loadDecodedPreamble (s : State) : State := pullPair .x4 .x5 112 s

theorem loadPreambleResult {base : Addr} {s : State} (image : Loaded base s.mem) (running : s.status = .Running)
    (pc : s.pc = base + 304#64) (aligned : s.spAligned = true)
    (first : s.mem.canRead (s.sp + 112#64) 8 = true) (second : s.mem.canRead (s.sp + 120#64) 8 = true) :
    WrapperSteps base [(⟨76, by decide⟩, s)] s (loadDecodedPreamble s) := by
  have high : s.mem.canRead (s.sp + 112#64 + 8#64) 8 = true := by
    rw [BitVec.add_assoc, show 112#64 + 8#64 = 120#64 from rfl]
    exact second
  exact WrapperSteps.one ⟨76, by decide⟩ pc (by decide +kernel) image running
    (restore_pair (program base) s .x4 .x5 112 aligned first high)

theorem loadPreambleWords (s : State) :
    (loadDecodedPreamble s).readReg64 .x4 = s.mem.read64 (s.sp + 112#64) ∧
      (loadDecodedPreamble s).readReg64 .x5 = s.mem.read64 (s.sp + 120#64) := by
  simp [loadDecodedPreamble, pullPair, State.advancePC, State.readReg64, State.writeReg64,
    RegFile.read, RegFile.write, BitVec.add_assoc]

end Snappy.FrameUncompress.ARM64

import SnappyProofs.FrameUncompress.ARM64ReaderCall
import SnappyProofs.FrameUncompress.ARM64CalleeTrace
import SnappyProofs.FrameUncompress.ARM64NativeTrace

namespace Snappy.FrameUncompress.ARM64

open Arm64
open Snappy.ReadLength.ARM64 (CallState Event callRuns callReference callFootprint callABI callEffects)
open Snappy.UncompressBlock.ARM64 (Access)

set_option maxRecDepth 23000
set_option maxHeartbeats 6500000

structure ReaderReplay (origin : Invocation) (s : State) (bytes : List UInt8) (final : CallState)
    (trace : List Access) (events : List Event) : Prop where
  setup : WrapperSteps origin.code (readerEntryRows s) s (readerState origin.code s)
  typed : Snappy.ReadLength.ARM64.callEntry (readerInvocation origin.code s bytes)
  runs : ∃ n, callRuns (readerInvocation origin.code s bytes) final n events
  observed : trace = NativeTrace (readerEntryRows s) ++ events.flatMap readerAccess

theorem invokeChunkReader (verified : CalleeProofs) {origin : Invocation} {s : State} {bytes : List UInt8}
    (entry : Entry origin) (image : Loaded origin.code s.mem) (running : s.status = .Running)
    (pc : s.pc = origin.code + 284#64) (aligned : s.spAligned = true)
    (writable : StackWritable s.mem s.sp) (apart : StackCodeSeparate origin.code s.sp)
    (grants : ReaderGrants origin.code s bytes) :
    ∃ (final : CallState) (count : Nat) (trace : List Access) (events : List Event),
      ActualPath origin count trace s final.cpu ∧ count ≤ 86 ∧
      final.cpu.pc = origin.code + 300#64 ∧ final.cpu.status = .Running ∧
      callReference (readerInvocation origin.code s bytes) final ∧
      callFootprint (readerInvocation origin.code s bytes) final events ∧
      callABI (readerInvocation origin.code s bytes) final ∧
      callEffects (readerInvocation origin.code s bytes) final ∧ ReaderReplay origin s bytes final trace events := by
  obtain ⟨setup, _⟩ := enterReader image running pc aligned writable apart
  have typed := frameReaderEntry running grants
  obtain ⟨final, count, events, _, run, bound, ref, owned, abi, effects⟩ := Reader.invoke (base := origin.code) verified typed
  have executed := (wrapperNativePath entry setup).append (readerPath entry run.2.2.2.2)
  have link : final.cpu.pc = origin.code + 300#64 :=
    run.2.2.2.1.trans (readerArgumentsWords origin.code s).2.2.1
  refine ⟨final, _, _, events, executed, ?_, link, run.2.2.1, ref, owned, abi, effects, ⟨setup, typed, ⟨count, run⟩, rfl⟩⟩
  change 4 + events.length ≤ 86
  rw [run.2.1]
  omega

end Snappy.FrameUncompress.ARM64

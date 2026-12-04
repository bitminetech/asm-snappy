import SnappyProofs.FrameUncompress.ARM64Saved
import SnappyProofs.FrameUncompress.ARM64Refusals
import SnappyProofs.FrameUncompress.ARM64WrapperTrace
import SnappyProofs.FrameUncompress.ARM64ReturnTrace

namespace Snappy.FrameUncompress.ARM64

open Arm64
open Snappy.GetUncompressedLength.ARM64 (StackReadable)
open Snappy.UncompressBlock.ARM64 (Access)

set_option maxRecDepth 24000
set_option maxHeartbeats 5500000

structure FrameReady (origin : Invocation) (s : State) : Prop where
  image : Loaded origin.code s.mem
  running : s.status = .Running
  saved : Saved origin.cpu s.mem
  frame : s.sp = frameBase origin.cpu
  aligned : s.spAligned = true
  readable : StackReadable s.mem s.sp
  vectors : s.vregs = origin.cpu.vregs

theorem nativeReturn {origin : Invocation} {s : State} (entry : Entry origin)
    (ready : FrameReady origin s) (atReturn : s.pc = origin.code + 548#64) :
    ∃ trace, ActualPath origin 7 trace s (returned s) ∧
      ABI origin {origin with cpu := returned s} ∧ (returned s).status = .Running ∧
      (returned s).pc = origin.cpu.readReg64 .lr ∧ (returned s).mem = s.mem ∧
      (returned s).readReg64 .x0 = s.readReg64 .x0 ∧ (∀ earlier, Owned origin earlier trace) ∧
      trace = localTrace origin.code (frameRegion origin).base returnSchedule := by
  have path := returnFromFrame ready.image ready.running atReturn ready.aligned ready.readable
  have restored := returnedRegisters ready.frame ready.saved
  have returnedState := returnedFrame s
  have stack : (returned s).sp = origin.cpu.sp := by
    rw [returnedState.2.1, ready.frame, frameBase, BitVec.sub_add_cancel]
  have link : (returned s).pc = origin.cpu.readReg64 .lr := restored.1
  have vec : (returned s).vregs = origin.cpu.vregs := ready.vectors
  have frame : s.sp = (frameRegion origin).base := by
    rw [ready.frame]
    change origin.cpu.sp - 144#64 = origin.stack - 144#64
    rw [entry.initialSP]
  refine ⟨_, wrapperNativePath entry path, ⟨stack, restored.1, restored.2, vec⟩, ready.running,
    link, returnedState.2.2.1, returnedState.2.2.2.1, nativeGrantsOwned entry path (returnGrants entry frame path), ?_⟩
  rw [returnTraceActual path, frame]

theorem nativeRefusal {origin : Invocation} {s : State} (entry : Entry origin) (start : FrameReady origin s)
    (reason : SnappyReference.Refusal) (known : reason ≠ .tooLarge)
    (atReason : s.pc = refusalAddress origin.code reason) :
    ∃ final count trace, ActualPath origin count trace s final ∧ count ≤ 9 ∧
      ABI origin {origin with cpu := final} ∧ final.status = .Running ∧
      final.pc = origin.cpu.readReg64 .lr ∧ final.mem = s.mem ∧
      final.readReg64 .x0 = BitVec.ofNat 64 reason.status ∧ (∀ earlier, Owned origin earlier trace) ∧
      trace = sequentialFetch origin.code (refusalSites reason) ++ localTrace origin.code (frameRegion origin).base returnSchedule := by
  obtain ⟨rows, refused, short, sites⟩ := refusalWritesStatus reason known start.image start.running atReason
  obtain ⟨marks, marksOwned⟩ := stepsOnly entry refused sites (refusalSitesScalar reason)
  let ready := (s.writeReg64 .x0 (BitVec.ofNat 64 reason.status)).setPC (origin.code + 548#64)
  have readyFacts : FrameReady origin ready :=
    ⟨start.image, start.running, start.saved, start.frame, start.aligned, start.readable, start.vectors⟩
  obtain ⟨tail, returned, abi, running, pc, memory, status, returnOwned, tailTrace⟩ := nativeReturn entry readyFacts rfl
  have code : ready.readReg64 .x0 = BitVec.ofNat 64 reason.status := by
    simp [ready, State.setPC, State.writeReg64, State.readReg64, RegFile.write, RegFile.read]
  exact ⟨_, _, _, marks.append returned, by omega, abi, running, pc, memory, status.trans code,
    (fun earlier => (marksOwned earlier).join (returnOwned _)), by rw [tailTrace]⟩

end Snappy.FrameUncompress.ARM64

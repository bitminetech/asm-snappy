import SnappyProofs.FrameUncompress.ARM64DataPrelude

namespace Snappy.FrameUncompress.ARM64

open Arm64
open Snappy.UncompressBlock.ARM64 (ByteView)

set_option maxRecDepth 23000
set_option maxHeartbeats 6500000

def localStore (s : State) (offset : Nat) (value : Addr) : State :=
  s.setMem (s.mem.write64 (s.sp + BitVec.ofNat 64 offset) value)

theorem liveFrameOf {origin : Invocation} {s : State} {used : Nat} {out : ByteArray}
    (ready : LoopReady origin (s.setPC (origin.code + 88#64)) used out) : FrameReady origin s := by
  have f := ready.frame
  exact ⟨f.image, f.running, f.saved, f.frame, f.aligned, f.readable, f.vectors⟩

theorem localStackGrants {origin : Invocation} {s : State} (entry : Entry origin)
    (frame : FrameReady origin s) (m : MemoryFrame origin s.mem) :
    StackWritable s.mem s.sp ∧ StackCodeSeparate origin.code s.sp := by
  have writable := m.writeGrant entry (region := frameRegion origin) (by simp [mutableRegions])
  refine ⟨fun i inside => writable _ _ (by decide) (localFrameWord entry frame inside), ?_⟩
  rw [liveFrameBase entry frame]
  exact codeApartFromFrame entry

theorem LoopReady.writeTemporary {origin : Invocation} {before : State} {used : Nat} {out : ByteArray}
    (entry : Entry origin) (ready : LoopReady origin (before.setPC (origin.code + 88#64)) used out)
    (offset : Nat) (safe : 96 ≤ offset) (fits : offset + 8 ≤ 144) (value : Addr) :
    LoopReady origin ((localStore before offset value).setPC (origin.code + 88#64)) used out := by
  let after := localStore before offset value
  have frame := liveFrameOf ready
  have slot := localFrameWord entry frame fits
  have memory : MemoryFrame origin after.mem := ready.memory.writeWord entry (by simp [mutableRegions]) slot value
  have sameFrame := frame.afterLocalWord (after := after) entry rfl rfl rfl offset safe fits value rfl memory
  have bytes : ByteView after.mem (origin.output + 24#64) out :=
    outputViewAfterLocalWord entry frame fits value (by have := ready.enough; have := ready.outputRange; omega) ready.view
  have cap : after.mem.read64 origin.output = origin.cpu.mem.read64 origin.output :=
    (outputCapacityAfterLocalWord entry frame fits value).trans ready.capacity
  exact ready.resume sameFrame memory (fun _ _ _ => rfl) bytes cap

theorem transferReady {origin : Invocation} {before after : State} {used : Nat} {out : ByteArray}
    (ready : LoopReady origin (before.setPC (origin.code + 88#64)) used out)
    (memory : after.mem = before.mem) (stack : after.sp = before.sp) (running : after.status = before.status)
    (vectors : after.vregs = before.vregs) (regs : SameLoopRegisters after before) :
    LoopReady origin (after.setPC (origin.code + 88#64)) used out :=
  ready.readOnly (after := after) memory stack running vectors regs

end Snappy.FrameUncompress.ARM64

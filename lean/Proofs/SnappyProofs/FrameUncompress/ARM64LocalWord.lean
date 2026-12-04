import SnappyProofs.FrameUncompress.ARM64ChecksumGrants
import SnappyProofs.FrameUncompress.ARM64LoopInvariant

namespace Snappy.FrameUncompress.ARM64

open Arm64 SnappyProofs.ARM64Memory
open Snappy.ReadLength.ARM64 (Region containsOffset)
open Snappy.UncompressBlock.ARM64 (ByteView)

set_option maxRecDepth 24000
set_option maxHeartbeats 6000000

theorem frameOutsideOutput {origin : Invocation} (entry : Entry origin) :
    (frameRegion origin).disjoint (outputRegion origin) := by
  have separated := entry.mutableSeparate
  change [frameRegion origin, outputRegion origin, consumedRegion origin].Pairwise Region.disjoint at separated
  exact (List.pairwise_cons.mp separated).1 _ (by simp)

theorem localFrameWord {origin : Invocation} {s : State} (entry : Entry origin)
    (frame : FrameReady origin s) {offset : Nat} (fits : offset + 8 ≤ 144) :
    (frameRegion origin).contains ⟨s.sp + BitVec.ofNat 64 offset, 8⟩ := by
  rw [liveFrameBase entry frame]
  exact frameWindow entry fits (by decide)

theorem keepFrameWord {origin : Invocation} {s : State} (_entry : Entry origin)
    (frame : FrameReady origin s) {offset : Nat} (temporary : 96 ≤ offset) (fits : offset + 8 ≤ 144)
    (value : Addr) : Saved origin.cpu (s.mem.write64 (s.sp + BitVec.ofNat 64 offset) value) := by
  apply frame.saved.keeps
  intro i within
  apply write64_cells_outside
  intro j width alias
  have stack := frame.frame
  rw [← stack, BitVec.add_assoc, ← BitVec.ofNat_add] at alias
  have bits := congrArg (fun a : Addr => (a - s.sp).toNat) alias
  simp only [BitVec.add_comm s.sp _, BitVec.add_sub_cancel, BitVec.toNat_ofNat] at bits
  have small : i < 2 ^ 64 := by omega
  have other : offset + j < 2 ^ 64 := by omega
  rw [Nat.mod_eq_of_lt small, Nat.mod_eq_of_lt other] at bits
  omega

theorem outputCellAfterLocalWord {origin : Invocation} {s : State} (entry : Entry origin)
    (frame : FrameReady origin s) {offset : Nat} (fits : offset + 8 ≤ 144)
    (value : Addr) {ptr : Addr} (inside : (outputRegion origin).contains ⟨ptr, 1⟩) :
    (s.mem.write64 (s.sp + BitVec.ofNat 64 offset) value).cells ptr = s.mem.cells ptr := by
  have word := localFrameWord entry frame fits
  have valid := entry.valid (frameRegion origin) (by simp [mutableRegions])
  apply write64_cells_outside
  intro j lane alias
  exact regionPointDisjoint (frameOutsideOutput entry) (regionLane valid word lane) (alias ▸ inside)

theorem outputCapacityAfterLocalWord {origin : Invocation} {s : State} (entry : Entry origin)
    (frame : FrameReady origin s) {offset : Nat} (fits : offset + 8 ≤ 144) (value : Addr) :
    (s.mem.write64 (s.sp + BitVec.ofNat 64 offset) value).read64 origin.output = s.mem.read64 origin.output := by
  apply read64_eq_of_cells
  intro i within
  have valid := entry.valid (outputRegion origin) (by simp [mutableRegions])
  exact outputCellAfterLocalWord entry frame fits value (containsOffset valid (i := i) (width := 1)
    (by change i + 1 ≤ max 8 origin.capacity; omega) (by decide))

theorem outputViewAfterLocalWord {origin : Invocation} {s : State} (entry : Entry origin)
    (frame : FrameReady origin s) {offset : Nat} (fits : offset + 8 ≤ 144) (value : Addr)
    {out : ByteArray} (room : 24 + out.size ≤ origin.capacity)
    (bytes : ByteView s.mem (origin.output + 24#64) out) :
    ByteView (s.mem.write64 (s.sp + BitVec.ofNat 64 offset) value) (origin.output + 24#64) out := by
  intro i within
  have valid := entry.valid (outputRegion origin) (by simp [mutableRegions])
  have point := containsOffset valid (i := 24 + i) (width := 1)
    (by change 24 + i + 1 ≤ max 8 origin.capacity; omega) (by decide)
  rw [BitVec.ofNat_add, ← BitVec.add_assoc] at point
  change (outputRegion origin).contains ⟨origin.output + 24#64 + BitVec.ofNat 64 i, 1⟩ at point
  have same := outputCellAfterLocalWord entry frame fits value point
  rw [Memory.read8, same]
  exact bytes i within

theorem FrameReady.afterLocalWord {origin : Invocation} {before after : State}
    (entry : Entry origin) (frame : FrameReady origin before)
    (sp : after.sp = before.sp) (running : after.status = before.status) (vectors : after.vregs = before.vregs)
    (offset : Nat) (temporary : 96 ≤ offset) (fits : offset + 8 ≤ 144) (value : Addr)
    (writes : after.mem = before.mem.write64 (before.sp + BitVec.ofNat 64 offset) value)
    (memory : MemoryFrame origin after.mem) : FrameReady origin after := by
  have data : Saved origin.cpu after.mem := by
    rw [writes]
    exact keepFrameWord entry frame temporary fits value
  have aligned : after.spAligned = true := by unfold State.spAligned; rw [sp]; exact frame.aligned
  refine ⟨(memory.codes entry).wrapper, running.trans frame.running, data, sp.trans frame.frame, aligned,
    ?_, vectors.trans frame.vectors⟩
  intro i within
  rw [sp]
  apply memory.readGrant entry (region := frameRegion origin) (by simp) _ _ (by decide)
  exact localFrameWord entry frame (by omega)

end Snappy.FrameUncompress.ARM64

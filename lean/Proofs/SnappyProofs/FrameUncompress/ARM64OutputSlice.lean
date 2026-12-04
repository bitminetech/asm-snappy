import SnappyProofs.FrameUncompress.ARM64LocalWord

namespace Snappy.FrameUncompress.ARM64

open Arm64 SnappyProofs.ARM64Memory
open Snappy.ReadLength.ARM64 (Region containsOffset)
open Snappy.UncompressBlock.ARM64 (ByteView)

set_option maxRecDepth 24000
set_option maxHeartbeats 6500000

def outputSuffix (origin : Invocation) (previous size : Nat) : Region :=
  slice (outputRegion origin) (24 + previous) size

structure OutputChange (origin : Invocation) (before final : Memory) (previous size : Nat) : Prop where
  room : 24 + previous + size ≤ (outputRegion origin).size
  cells : ∀ a, ¬(outputSuffix origin previous size).contains ⟨a, 1⟩ → final.cells a = before.cells a

theorem OutputChange.stackCell {origin : Invocation} {before final : Memory} {previous size : Nat}
    (effect : OutputChange origin before final previous size) (entry : Entry origin) {a : Addr}
    (owned : (frameRegion origin).contains ⟨a, 1⟩) : final.cells a = before.cells a := by
  apply effect.cells
  intro overlap
  exact regionPointDisjoint (frameOutsideOutput entry) owned (sliceContains entry.outputEnd effect.room overlap)

theorem OutputChange.stackWord {origin : Invocation} {before final : Memory} {previous size : Nat}
    (effect : OutputChange origin before final previous size) (entry : Entry origin) {a : Addr}
    (owned : (frameRegion origin).contains ⟨a, 8⟩) : final.read64 a = before.read64 a := by
  apply read64_eq_of_cells
  intro i within
  exact effect.stackCell entry (regionLane (entry.valid _ (by simp [mutableRegions])) owned within)

theorem OutputChange.capacity {origin : Invocation} {before final : Memory} {previous size : Nat}
    (effect : OutputChange origin before final previous size) (entry : Entry origin) :
    final.read64 origin.output = before.read64 origin.output := by
  apply read64_eq_of_cells
  intro i small
  apply effect.cells
  intro overlap
  have outputAddr := sliceAddress entry.outputEnd (offset := i) (by have := effect.room; omega)
  have payloadAddr := sliceAddress entry.outputEnd (offset := 24 + previous) (by have := effect.room; omega)
  have lower : (origin.output + BitVec.ofNat 64 (24 + previous)).toNat ≤
      (origin.output + BitVec.ofNat 64 i).toNat := overlap.1
  change (origin.output + BitVec.ofNat 64 i).toNat = origin.output.toNat + i at outputAddr
  change (origin.output + BitVec.ofNat 64 (24 + previous)).toNat = origin.output.toNat + (24 + previous) at payloadAddr
  omega

theorem OutputChange.previous {origin : Invocation} {before final : Memory} {previous size : Nat} {out : ByteArray}
    (effect : OutputChange origin before final previous size) (entry : Entry origin)
    (length : out.size = previous) (bytes : ByteView before (origin.output + 24#64) out) :
    ByteView final (origin.output + 24#64) out := by
  intro i within
  have offset : i < previous := by omega
  have h : final.cells (origin.output + 24#64 + BitVec.ofNat 64 i) =
      before.cells (origin.output + 24#64 + BitVec.ofNat 64 i) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    apply effect.cells
    intro overlap
    have outputAddr := sliceAddress entry.outputEnd (offset := 24 + i) (by have := effect.room; omega)
    have payloadAddr := sliceAddress entry.outputEnd (offset := 24 + previous) (by have := effect.room; omega)
    have lower : (origin.output + BitVec.ofNat 64 (24 + previous)).toNat ≤
        (origin.output + BitVec.ofNat 64 (24 + i)).toNat := overlap.1
    change (origin.output + BitVec.ofNat 64 (24 + i)).toNat = origin.output.toNat + (24 + i) at outputAddr
    change (origin.output + BitVec.ofNat 64 (24 + previous)).toNat = origin.output.toNat + (24 + previous) at payloadAddr
    omega
  rw [Memory.read8, h]
  exact bytes i within

theorem FrameReady.afterOutput {origin : Invocation} {before after : State} (entry : Entry origin)
    (frame : FrameReady origin before) {previous size : Nat}
    (effect : OutputChange origin before.mem after.mem previous size) (memory : MemoryFrame origin after.mem)
    (sp : after.sp = before.sp) (running : after.status = before.status) (vectors : after.vregs = before.vregs) :
    FrameReady origin after := by
  have saved : Saved origin.cpu after.mem := by
    apply frame.saved.keeps
    intro i within
    rw [← frame.frame]
    have stack := liveFrameBase entry frame
    exact effect.stackCell entry (by rw [stack]; exact frameWindow entry (by omega) (by decide))
  have aligned : after.spAligned = true := by
    unfold State.spAligned
    rw [sp]
    exact frame.aligned
  refine ⟨(memory.codes entry).wrapper, running.trans frame.running, saved, sp.trans frame.frame,
    aligned, ?_, vectors.trans frame.vectors⟩
  intro i within
  rw [sp]
  exact memory.readGrant entry (region := frameRegion origin) (by simp) _ _ (by decide)
    (localFrameWord entry frame (by omega))

theorem outputAppend {mem : Memory} {base : Addr} {previous extra : ByteArray}
    (older : ByteView mem base previous)
    (new : ByteView mem (base + BitVec.ofNat 64 previous.size) extra) :
    ByteView mem base (previous ++ extra) := by
  intro i valid
  by_cases early : i < previous.size
  · rw [ByteArray.getElem_append_left early]
    exact older i early
  · let j := i - previous.size
    have total : i < previous.size + extra.size := by rwa [ByteArray.size_append] at valid
    have later : j < extra.size := by dsimp [j]; omega
    have index : i = previous.size + j := by dsimp [j]; omega
    have byte := new j later
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, ← index] at byte
    rw [ByteArray.getElem_append_right (by omega : previous.size ≤ i)]
    exact byte

end Snappy.FrameUncompress.ARM64

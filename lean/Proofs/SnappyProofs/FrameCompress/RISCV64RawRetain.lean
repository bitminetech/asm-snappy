import SnappyProofs.FrameCompress.RISCV64RawCall
import SnappyProofs.FrameCompress.RISCV64GateMemory

noncomputable section

set_option maxRecDepth 18000
set_option maxHeartbeats 4000000

namespace Snappy.FrameCompress.RISCV64
open LeanRV64D SnappyProofs.RISCV64Scalar SnappyProofs.ARM64Memory
open Snappy.Compress.RISCV64
open Snappy.ReadLength.RISCV64 (Event Region separatedPoint)
open Snappy.GetUncompressedLength.RISCV64 (byteOffsetNat containsSubregion)

theorem raw_preserves_stack {s : Invocation} (entry : Entry rawImage s)
    {cur after : Cursor s} {position width : Nat} {encoded : ByteArray} {trace : List Event}
    (ready : RawReady s cur position width)
    (returned : EncoderReturned s rawImage (rawCall cur position width) after encoded trace)
    {offset : Nat} (earlier : offset + 8 ≤ 104) :
    after.memory.read64 (s.place.stackAt offset) = cur.memory.read64 (s.place.stackAt offset) := by
  apply read64_eq_of_cells
  intro i small
  rw [stackAt_add]
  let atByte := s.place.stackAt (offset + i)
  have index : offset + i < 112 := by omega
  have natAddr : atByte.toNat = s.place.stackBase.toNat + (offset + i) := byteOffsetNat (stackValid entry) index
  have frame := rawGeometry entry ready
  have mapped : s.place.fullStack.contains atByte 1 :=
    stackWithin entry (by change offset + i + 1 ≤ 112; omega) (by decide)
  have table := containsSubregion frame.scratch frame.table
  have target := containsSubregion frame.scratch frame.target
  apply (returned.outside atByte ?_).1
  intro modified
  rcases modified with cursor | workspace | lower | output
  · have cursorBase : (s.place.stackAt 104).toNat = s.place.stackBase.toNat + 104 :=
      byteOffsetNat (stackValid entry) (by decide : 104 < 112)
    change (s.place.stackAt 104).toNat ≤ atByte.toNat ∧
      atByte.toNat + 1 ≤ (s.place.stackAt 104).toNat + 8 at cursor
    rw [natAddr, cursorBase] at cursor
    omega
  · exact separatedPoint (scratchStackSeparate entry) (containsSubregion table workspace) mapped
  · change (cur.cpu.reg 2 - 96#64).toNat ≤ atByte.toNat ∧
      atByte.toNat + 1 ≤ (cur.cpu.reg 2 - 96#64).toNat + 96 at lower
    have base := (stackGeometry entry).1
    change (s.place.stackBase - 96#64).toNat = s.place.stackBase.toNat - 96 at base
    rw [ready.stack, base, natAddr] at lower
    have noWrap := entry.stackBefore
    omega
  · have actual := actualPatchWithin returned.bound
    exact separatedPoint (scratchStackSeparate entry) (containsSubregion target (containsSubregion actual output)) mapped

theorem scratchData_address {s : Invocation} (entry : Entry rawImage s) (space : ProducesOutput s.place)
    {i : Nat} (small : i < 65536) : (preambleAt s.place + BitVec.ofNat 64 i).toNat =
      (scratchData s.place).base.toNat + (32768 + i) := by
  have address : preambleAt s.place + BitVec.ofNat 64 i =
      (scratchData s.place).base + BitVec.ofNat 64 (32768 + i) := by
    change s.place.scratch.base + 32776#64 + BitVec.ofNat 64 i = s.place.scratch.base + 8#64 + BitVec.ofNat 64 (32768 + i)
    have exactOffset : 8#64 + 32768#64 = 32776#64 := by decide +kernel
    rw [BitVec.ofNat_add, BitVec.add_assoc (s.place.scratch.base) (8#64), ← BitVec.add_assoc (8#64),
      exactOffset, ← BitVec.add_assoc]
  rw [address]
  exact byteOffsetNat (scratch_native entry space) (by
    change 32768 + i < 109264
    omega)

theorem raw_preserves_preamble {s : Invocation} (entry : Entry rawImage s)
    {cur after : Cursor s} {position width : Nat} {encoded : ByteArray} {trace : List Event}
    (ready : RawReady s cur position width)
    (returned : EncoderReturned s rawImage (rawCall cur position width) after encoded trace)
    {i : Nat} (inside : i < (Snappy.FrameCompress.preamble width).length) :
    (after.memory.cells (preambleAt s.place + BitVec.ofNat 64 i)) =
      cur.memory.cells (preambleAt s.place + BitVec.ofNat 64 i) := by
  let addr := preambleAt s.place + BitVec.ofNat 64 i
  have len := Snappy.FrameCompress.preamble_size width ready.widthRange.2
  have atByte : addr.toNat = (scratchData s.place).base.toNat + (32768 + i) :=
    scratchData_address entry ready.space (by omega)
  have headByte : (scratchData s.place).contains addr 1 := by
    have limit := (scratch_native entry ready.space)
    unfold Region.contains Region.valid at *
    change (scratchData s.place).base.toNat ≤ addr.toNat ∧
      addr.toNat + 1 ≤ (scratchData s.place).base.toNat + 109264
    rw [atByte]
    omega
  have frame := rawGeometry entry ready
  have overall := containsSubregion frame.scratch headByte
  apply (returned.outside addr ?_).1
  intro changed
  rcases changed with cursor | table | stack | output
  · exact separatedPoint (scratchStackSeparate entry) overall (containsSubregion frame.cursor cursor)
  · change (scratchData s.place).base.toNat ≤ addr.toNat ∧
      addr.toNat + 1 ≤ (scratchData s.place).base.toNat + 32768 at table
    rw [atByte] at table
    omega
  · exact separatedPoint (scratchStackSeparate entry) overall (containsSubregion frame.stack stack)
  · have dest : (rawCall cur position width).target.toNat =
        (scratchData s.place).base.toNat + (32768 + (Snappy.FrameCompress.preamble width).length) :=
      scratchData_address entry ready.space (by omega)
    have notBefore := output.1
    change (rawCall cur position width).target.toNat ≤ addr.toNat at notBefore
    rw [dest, atByte] at notBefore
    omega

end Snappy.FrameCompress.RISCV64

import SnappyProofs.FrameCompress.ARM64Empty

namespace Snappy.FrameCompress.ARM64

open Arm64 SnappyProofs.ARM64Memory
open EthLib.Networking.Snappy

theorem empty_header (s : Invocation) :
    (emptyOutputMemory s).read64 (s.place.target.base + 8#64) = 24#64 ∧
      (emptyOutputMemory s).read64 (s.place.target.base + 16#64) = 10#64 := by
  constructor
  · unfold emptyOutputMemory
    rw [write64_read64_outside, write64_read64_same]
    intro i hi j hj same
    simp only [BitVec.add_assoc] at same
    have w := (BitVec.add_right_inj s.place.target.base).mp same
    have natural := congrArg BitVec.toNat w
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at natural
    omega
  · exact write64_read64_same _ _ _

private theorem readWrittenByte (memory : Memory) (a dest : Addr) (value : BitVec 8) :
    (memory.write8 dest value).read8 a = if a = dest then value else memory.read8 a := by
  by_cases same : a = dest <;> simp [Memory.read8, Memory.write8, same]

@[simp] private theorem offsetZero (a : Addr) : a + 0#64 = a := BitVec.add_zero _

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
theorem empty_stream_byte (s : Invocation) (i : Fin 10) :
    (emptyOutputMemory s).read8 (s.place.target.base + 24#64 + BitVec.ofNat 64 i.val) =
      (streamIdentifier[i.val]'(by exact i.isLt)).toBitVec := by
  have possibilities :
      i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 ∨ i.val = 4 ∨ i.val = 5 ∨ i.val = 6 ∨
        i.val = 7 ∨ i.val = 8 ∨ i.val = 9 := by
    have within := i.isLt
    omega
  rcases i with ⟨i, h⟩
  rcases possibilities with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [emptyOutputMemory, identifierMemory, streamIdentifier, Memory.writeSized, Memory.write64,
      Memory.write16, readWrittenByte, BitVec.add_assoc]

end Snappy.FrameCompress.ARM64

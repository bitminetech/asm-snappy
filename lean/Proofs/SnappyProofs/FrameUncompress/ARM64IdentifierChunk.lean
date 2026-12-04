import SnappyProofs.FrameUncompress.ARM64ChunkStep
import SnappyProofs.FrameUncompress.ARM64DataView

namespace Snappy.FrameUncompress.ARM64

open Arm64 SnappyReference
open Snappy.ReadLength.ARM64 (containsOffset)
open Snappy.UncompressBlock.ARM64 (Access)
open EthLib.Networking.Snappy (streamIdentifier)

set_option maxRecDepth 24000
set_option maxHeartbeats 7000000

theorem mappedInputByte {origin : Invocation} {m : Memory}
    (entry : Entry origin) (memory : MemoryFrame origin m) (i : Nat) (within : i < origin.bytes.size) :
    m.read8 (origin.data + BitVec.ofNat 64 i) = (origin.bytes[i]'within).toBitVec := by
  have valid := entry.valid (dataRegion origin) (by simp [borrowedRegions])
  have location := containsOffset valid (i := i) (width := 1)
    (by change i + 1 ≤ origin.bytes.size; omega) (by decide)
  have same := memory.borrowed entry (region := dataRegion origin) (by simp [borrowedRegions]) location
  change m.cells (origin.data + BitVec.ofNat 64 i) =
    origin.cpu.mem.cells (origin.data + BitVec.ofNat 64 i) at same
  rw [Memory.read8, same]
  exact entry.stream i within

theorem identifierLowBytes {origin : Invocation} {s : State} {start : Nat}
    (entry : Entry origin) (memory : MemoryFrame origin s.mem)
    (pointer : s.readReg64 .x12 = origin.data + BitVec.ofNat 64 start)
    (fits : start + 4 ≤ origin.bytes.size) :
    identifierLow s = packedHeader (origin.bytes[start]'(by omega)) (origin.bytes[start + 1]'(by omega))
      (origin.bytes[start + 2]'(by omega)) (origin.bytes[start + 3]'(by omega)) := by
  have byte (i : Nat) (within : i < 4) :
      s.mem.read8 (s.readReg64 .x12 + BitVec.ofNat 64 i) = (origin.bytes[start + i]'(by omega)).toBitVec := by
    rw [pointer, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact mappedInputByte entry memory (start + i) (by omega)
  have first := byte 0 (by decide)
  change s.mem.read8 (s.readReg64 .x12 + 0#64) = _ at first
  rw [BitVec.add_zero] at first
  exact headerRead s.mem (s.readReg64 .x12) _ _ _ _ first (byte 1 (by decide)) (byte 2 (by decide)) (byte 3 (by decide))

theorem identifierPhysical {origin : Invocation} {s : State} {start : Nat}
    (entry : Entry origin) (memory : MemoryFrame origin s.mem)
    (pointer : s.readReg64 .x12 = origin.data + BitVec.ofNat 64 start)
    (fits : start + 6 ≤ origin.bytes.size) :
    (identifierLow s = 0x50614e73#32 ∧ identifierHigh s = 0x5970#16) ↔
      [(origin.bytes[start]'(by omega)), (origin.bytes[start + 1]'(by omega)),
        (origin.bytes[start + 2]'(by omega)), (origin.bytes[start + 3]'(by omega)),
        (origin.bytes[start + 4]'(by omega)), (origin.bytes[start + 5]'(by omega))] = streamIdentifier.drop 4 := by
  have byte (i : Nat) (within : i < 6) :
      s.mem.read8 (s.readReg64 .x12 + BitVec.ofNat 64 i) =
        (origin.bytes[start + i]'(by omega)).toBitVec := by
    rw [pointer, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact mappedInputByte entry memory (start + i) (by omega)
  have low := identifierLowBytes entry memory pointer (by omega)
  have high : identifierHigh s =
      (origin.bytes[start + 5]'(by omega)).toBitVec ++ (origin.bytes[start + 4]'(by omega)).toBitVec := by
    have b4 := byte 4 (by decide)
    have b5 := byte 5 (by decide)
    change s.mem.read8 (s.readReg64 .x12 + 4#64) = _ at b4
    change s.mem.read8 (s.readReg64 .x12 + 5#64) = _ at b5
    simp [identifierHigh, Memory.read16, BitVec.add_assoc, b4, b5]
  rw [low, high]
  exact identifierWords _ _ _ _ _ _

theorem identifierInputWidths {origin : Invocation} {s : State} {start : Nat}
    (entry : Entry origin) (memory : MemoryFrame origin s.mem)
    (pointer : s.readReg64 .x12 = origin.data + BitVec.ofNat 64 start) (fits : start + 6 ≤ origin.bytes.size) :
    s.mem.canRead (s.readReg64 .x12) 4 = true ∧ s.mem.canRead (s.readReg64 .x12 + 4#64) 2 = true := by
  have valid := entry.valid (dataRegion origin) (by simp [borrowedRegions])
  have read := memory.readGrant entry (region := dataRegion origin) (by simp [borrowedRegions])
  have lower := containsOffset valid (i := start) (width := 4)
    (by change start + 4 ≤ origin.bytes.size; omega) (by decide)
  have upper := containsOffset valid (i := start + 4) (width := 2)
    (by change start + 4 + 2 ≤ origin.bytes.size; omega) (by decide)
  rw [pointer]
  refine ⟨read _ _ (by decide) lower, ?_⟩
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact read _ _ (by decide) upper

end Snappy.FrameUncompress.ARM64

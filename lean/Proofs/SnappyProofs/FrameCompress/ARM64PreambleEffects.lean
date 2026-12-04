import SnappyProofs.FrameCompress.ARM64VarintLoop
import SnappyProofs.FrameCompress.ARM64Protected

namespace Snappy.FrameCompress.ARM64

open Arm64 SnappyProofs.ARM64Memory
open Snappy.ReadLength.ARM64 (Region)

theorem writePreambleBytes_perm (memory : Memory) (base address : Addr) (bytes : List UInt8) :
    (writePreambleBytes memory base bytes).perm address = memory.perm address := by
  induction bytes generalizing memory base with
  | nil => rfl
  | cons byte rest ih =>
    simp only [writePreambleBytes, ih, write8_perm]

theorem writePreambleBytes_outside (memory : Memory) (base address : Addr) (bytes : List UInt8)
    (apart : ∀ i < bytes.length, address ≠ base + BitVec.ofNat 64 i) :
    (writePreambleBytes memory base bytes).cells address = memory.cells address := by
  induction bytes generalizing memory base with
  | nil => rfl
  | cons byte rest ih =>
    rw [writePreambleBytes, ih]
    · have different : address ≠ base := by simpa using apart 0 (by simp)
      simp [Memory.write8, different]
    · intro i within
      have shifted := apart (1 + i) (by simp only [List.length_cons]; omega)
      simpa only [BitVec.ofNat_add, ← BitVec.add_assoc] using shifted

theorem writePreambleBytes_at (memory : Memory) (base : Addr) (bytes : List UInt8) (i : Nat)
    (fits : bytes.length < 2 ^ 64) (within : i < bytes.length) :
    (writePreambleBytes memory base bytes).read8 (base + BitVec.ofNat 64 i) = (bytes[i]'within).toBitVec ∧
      (writePreambleBytes memory base bytes).isLazyFree (base + BitVec.ofNat 64 i) = false := by
  induction bytes generalizing memory base i with
  | nil => simp at within
  | cons byte rest ih =>
    cases i with
    | zero =>
      have separate : ∀ j < rest.length, base ≠ base + 1#64 + BitVec.ofNat 64 j := by
        intro j bound same
        rw [BitVec.add_assoc, ← BitVec.ofNat_add] at same
        have word := (BitVec.add_right_inj base).mp ((BitVec.add_zero base).trans same)
        have numbers := congrArg BitVec.toNat word
        simp only [List.length_cons] at fits
        simp only [BitVec.toNat_ofNat] at numbers
        rw [Nat.mod_eq_of_lt (by omega : 1 + j < 2 ^ 64)] at numbers
        change 0 = 1 + j at numbers
        omega
      have equal := writePreambleBytes_outside (memory.write8 base byte.toBitVec) (base + 1#64) base rest separate
      simp only [writePreambleBytes, List.getElem_cons_zero,
        BitVec.add_zero, Memory.read8, Memory.isLazyFree]
      rw [equal]
      cases permission : memory.rawPerm base <;> simp [Memory.write8, permission]
    | succ i =>
      have length : i < rest.length := by simp only [List.length_cons] at within; omega
      have room : rest.length < 2 ^ 64 := by simp only [List.length_cons] at fits; omega
      have next := ih (memory.write8 base byte.toBitVec) (base + 1#64) i room length
      have addr : base + BitVec.ofNat 64 (i + 1) = base + 1#64 + BitVec.ofNat 64 i := by
        rw [Nat.add_comm i 1, BitVec.ofNat_add, BitVec.add_assoc]
      simpa only [addr, writePreambleBytes, List.getElem_cons_succ] using next

theorem Protected.preamble {s : Invocation} {memory : Memory} (kept : Protected s memory)
    (entry : Entry s) (region : Region) (valid : region.valid)
    (apart : ∀ r ∈ borrowed s.place, region.disjoint r) (offset : Nat) (bytes : List UInt8)
    (fits : offset + bytes.length ≤ region.size) :
    Protected s (writePreambleBytes memory (region.base + BitVec.ofNat 64 offset) bytes) := by
  refine ⟨fun a => (writePreambleBytes_perm _ _ a _).trans (kept.permissions a), ?_⟩
  intro r membership i inside
  apply (writePreambleBytes_outside _ _ _ _ ?_).trans
  · exact kept.bytes r membership i inside
  · intro j byte
    rw [BitVec.add_assoc region.base, ← BitVec.ofNat_add]
    exact Ne.symm (Snappy.GetUncompressedLength.ARM64.disjointOffsets valid
      (entry.region_valid r (List.mem_append_left _ membership)) (apart r membership)
      (i := offset + j) (by omega) inside)

end Snappy.FrameCompress.ARM64

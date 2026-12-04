import SnappyProofs.CompressBlock.ARM64Small
import SnappyProofs.CompressBlock.ARM64Layout
import SnappyProofs.CompressBlock.ARM64LiteralBytes

namespace Snappy.CompressBlock.ARM64

open Arm64
open SnappyProofs.ARM64Memory
open EthLib.Networking.Snappy

/-- The linked literal-only compressor emits the EthLib header and the
original source bytes, and advances the cursor past those exact bytes. -/
theorem positive_small_output {base : Addr} {s : State}
    (loaded : HasImage base s.mem) (running : s.status = .Running) (pc : s.pc = base)
    (descriptorRead : s.mem.canRead (s.readReg64 .x0) 8 = true)
    (lengthRead : s.mem.canRead (s.readReg64 .x0 + 8#64) 8 = true)
    (cursorRead : s.mem.canRead (s.readReg64 .x2) 8 = true)
    (count input output : Addr)
    (countValue : s.mem.read64 (s.readReg64 .x0 + 8#64) = count)
    (inputValue : s.mem.read64 (s.readReg64 .x0) = input)
    (outputValue : s.mem.read64 (s.readReg64 .x2) = output)
    (positive : 0 < count.toNat) (small : count.toNat < 17)
    (tagWrite : s.mem.canWrite output 1 = true)
    (tagOutsideCode : OutsideCode base output)
    (layout : LiteralLayout base (s.mem.write8 output (tagByte (count - 1))) input (output + 1) count.toNat)
    (tagApart : ∀ i < count.toNat, input + BitVec.ofNat 64 i ≠ output)
    (cursorWrite : s.mem.canWrite (s.readReg64 .x2) 8 = true)
    (cursorOutsideCode : ∀ k < 8, OutsideCode base (s.readReg64 .x2 + BitVec.ofNat 64 k))
    (cursorApart : ∀ k < 8, ∀ i ≤ count.toNat,
      output + BitVec.ofNat 64 i ≠ s.readReg64 .x2 + BitVec.ofNat 64 k) :
    ∃ final, FetchedSteps base s final ∧ final.readReg64 .x0 = 0 ∧
      [UInt8.ofBitVec (final.mem.read8 output)] = literalHeader count.toNat ∧
      (∀ i < count.toNat, final.mem.read8 (output + 1 + BitVec.ofNat 64 i) =
        s.mem.read8 (input + BitVec.ofNat 64 i)) ∧
      final.mem.read64 (s.readReg64 .x2) = output + 1 + count ∧
      final.pc = s.readReg64 .lr ∧ final.sp = s.sp ∧ final.status = .Running ∧
      (ReturnOutside base s → ∃ steps log, Invocation base s final steps log ∧ steps ≤ 22 + 6 * count.toNat) ∧
      final.mem = (literalPayloadMemory (s.mem.write8 output (tagByte (count - 1)))
        input (output + 1) count.toNat).write64 (s.readReg64 .x2) (output + 1 + count) ∧
      final.readReg64 .x5 = output + 1 + count := by
  obtain ⟨final, exec, success, memory, ret, stack, alive, invocation, outReg⟩ := positive_small_call loaded running pc
    descriptorRead lengthRead cursorRead count input output countValue inputValue outputValue
    positive small tagWrite tagOutsideCode layout.grant cursorWrite cursorOutsideCode
  let tagMem := s.mem.write8 output (tagByte (count - 1))
  let bodyMem := literalPayloadMemory tagMem input (output + 1) count.toNat
  have finalMem : final.mem = bodyMem.write64 (s.readReg64 .x2) (output + 1 + count) := memory
  have nextAddr (i : Nat) : output + 1 + BitVec.ofNat 64 i = output + BitVec.ofNat 64 (i + 1) := by
    change output + BitVec.ofNat 64 1 + BitVec.ofNat 64 i = _
    rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat, Nat.add_comm 1 i]
  have tagNotPayload : ∀ i < count.toNat, output ≠ output + 1 + BitVec.ofNat 64 i := by
    intro i range
    rw [nextAddr]
    intro same
    have off := (BitVec.add_right_inj output).mp ((BitVec.add_zero output).trans same)
    have natEq := congrArg BitVec.toNat off
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i + 1 < 2 ^ 64)] at natEq
    change 0 = i + 1 at natEq
    omega
  have atTag : final.mem.read8 output = tagByte (count - 1) := by
    rw [finalMem]
    unfold Memory.read8
    rw [write64_cells_outside _ _ _ _ (fun k hk => by
      simpa only [BitVec.ofNat_eq_ofNat, BitVec.add_zero] using cursorApart k hk 0 (Nat.zero_le _))]
    rw [show bodyMem.cells output = tagMem.cells output from
      literal_payload_outside tagMem input (output + 1) output count.toNat tagNotPayload]
    simp [tagMem, Memory.write8]
  have lengthTag : BitVec.ofNat 64 (count.toNat - 1) = count - 1 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat]
    have bounded := count.isLt
    change (count.toNat - 1) % 2 ^ 64 = (2 ^ 64 - 1 + count.toNat) % 2 ^ 64
    omega
  refine ⟨final, exec, success, ?_, ?_, ?_, ret, stack, alive, invocation, finalMem, outReg⟩
  · rw [atTag, tagByte_reference count.toNat (by omega), lengthTag]
  · intro i range
    have bodyBytes := literal_payload_exact tagMem input (output + 1) count.toNat (by omega)
      layout.disjoint i range
    have bodyRead : final.mem.read8 (output + 1 + BitVec.ofNat 64 i) =
        bodyMem.read8 (output + 1 + BitVec.ofNat 64 i) := by
      unfold Memory.read8
      rw [finalMem, write64_cells_outside]
      intro j hj
      rw [nextAddr]
      exact cursorApart j hj (i + 1) (by omega)
    rw [bodyRead, bodyBytes]
    exact read_byte_outside s.mem _ output _ (tagApart i range)
  · rw [finalMem, write64_read64_same]

end Snappy.CompressBlock.ARM64

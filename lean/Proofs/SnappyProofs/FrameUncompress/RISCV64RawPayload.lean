import SnappyProofs.FrameUncompress.RISCV64RawMemory
import SnappyProofs.FrameUncompress.RISCV64RawSetup
import SnappyProofs.FrameUncompress.RISCV64Saved
import SnappyProofs.UncompressBlock.RISCV64TransferReference

noncomputable section

namespace Snappy.FrameUncompress.RISCV64

open LeanRV64D SnappyProofs.RISCV64Scalar SnappyProofs.ARM64Memory
open Snappy.ReadLength.RISCV64 (Event site)
open Snappy.UncompressBlock.RISCV64 (ByteView)

def bodyBytes (p : Placement) (offset length : Nat) : ByteArray :=
  p.bytes.extract offset (offset + length)

theorem bodySize (p : Placement) {offset length : Nat} (fits : offset + length ≤ p.bytes.size) :
    (bodyBytes p offset length).size = length := by simp only [bodyBytes, ByteArray.size_extract]; omega

def rawPayloadTrace (p : Placement) (source dest len : Nat) : List Event :=
  rawSetupTrace p ++ rawCopyTrace p source dest len ++ [site p.code 254 2]

structure RawPayload (start : Invocation) (before after : Cursor start) (source produced len : Nat) : Prop where
  pc : after.cpu.pc = start.place.code + 322#64
  registers : ∀ r : Reg, r ≠ 5 → r ≠ 6 → r ≠ 7 → r ≠ 30 → after.cpu.reg r = before.cpu.reg r
  outputPointer : after.memory.read64 (stackSlot start.place 12) = start.place.output + BitVec.ofNat 64 (24 + produced)
  outputLength : after.memory.read64 (stackSlot start.place 13) = BitVec.ofNat 64 len
  checksum : after.memory.read64 (stackSlot start.place 14) = before.memory.read64 (stackSlot start.place 14)
  frame : FrameSaved start before.memory → FrameSaved start after.memory
  cells : ∀ address, ¬(⟨start.place.output + BitVec.ofNat 64 (24 + produced), len⟩ : Snappy.ReadLength.RISCV64.Region).contains address 1 →
    ¬start.place.frame.contains address 1 → after.memory.cells address = before.memory.cells address
  bytes : ByteView after.memory (start.place.output + BitVec.ofNat 64 (24 + produced)) (bodyBytes start.place source len)

set_option maxRecDepth 4096 in
theorem rawPayloadReplay {start : Invocation} (entry : Entry start) (before : Cursor start)
    {source produced len : Nat} (pc : before.cpu.pc = start.place.code + 224#64)
    (sp : before.cpu.reg 2 = start.place.stack) (out : before.cpu.reg 20 = start.place.output)
    (producedWord : before.cpu.reg 23 = BitVec.ofNat 64 produced)
    (sourceWord : before.cpu.reg 7 = start.place.data + BitVec.ofNat 64 source)
    (lenWord : before.cpu.reg 30 = BitVec.ofNat 64 len)
    (sourceFits : source + len ≤ start.place.bytes.size)
    (outputFits : 24 + produced + len ≤ start.place.outputBytes.size) :
    ∃ after : Cursor start, Path start.place.code (rawPayloadTrace start.place source (24 + produced) len)
      before.machine after.machine ∧ RawPayload start before after source produced len := by
  obtain ⟨packed, setup, descriptor⟩ := rawSetup entry before pc sp out
  have dst : rawDestination start.place (before.cpu.reg 23) = start.place.output + BitVec.ofNat 64 (24 + produced) := by
    rw [rawDestination, producedWord, BitVec.ofNat_add, BitVec.add_assoc]
  have packedDest : packed.cpu.reg 5 = copyAddress start.place.output (24 + produced) := descriptor.destination.trans dst
  have packedSrc : packed.cpu.reg 7 = copyAddress start.place.data source :=
    (descriptor.registers 7 (by decide)).trans sourceWord
  have packedLen := (descriptor.registers 30 (by decide)).trans lenWord
  obtain ⟨copied, path, copyPC, keeps, mem⟩ :=
    rawCopyReplay entry packed source (24 + produced) len descriptor.pc packedSrc packedDest packedLen sourceFits outputFits
  let jump : AtRow 254 2 (.C_J 34) := ⟨rfl, rfl, rfl, rfl⟩
  obtain ⟨after, last, v, finalMem⟩ := jumpRow entry copied 34 jump copyPC (target := 322) (by decide +kernel) (by decide)
  have joined := (setup.append path).append (Path.step last (.done _))
  have wordStay (i : Fin 16) : after.memory.read64 (stackSlot start.place i) = packed.memory.read64 (stackSlot start.place i) := by
    rw [finalMem, mem]
    apply read64_eq_of_cells
    intro j hj
    have holds := (stackRowAddress entry before.cpu sp i).2.1
    have frame : start.place.frame ∈ start.place.mutable := by simp [Placement.mutable]
    have lane := (Snappy.GetUncompressedLength.RISCV64.containedAt (entryMutable entry frame) holds hj).2
    exact rawCopyPreservesFrame entry packed.memory source (24 + produced) len outputFits lane
  refine ⟨after, joined, ⟨congrArg CPU.pc v, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro r h5 h6 h7 h30
    rw [v]
    exact (keeps r h5 h6 h7 h30).trans (descriptor.registers r h5)
  · rw [wordStay 12, descriptor.memory, rawSetupMemory, slotPairWord, ite_eq_right (by decide : (12 : Fin 16) ≠ 13),
      slotPairWord, ite_eq_left rfl, dst]
  · rw [wordStay 13, descriptor.memory, rawSetupMemory, slotPairWord, ite_eq_left rfl, lenWord]
  · rw [wordStay 14, descriptor.memory, rawSetupMemory, slotPairWord, ite_eq_right (by decide : (14 : Fin 16) ≠ 13),
      slotPairWord, ite_eq_right (by decide : (14 : Fin 16) ≠ 12)]
  · intro saved i small
    have h := (saved.writeLocal (slot := 12) (by decide) (by decide) (rawDestination start.place (before.cpu.reg 23))).writeLocal
      (slot := 13) (by decide) (by decide) (before.cpu.reg 30)
    apply (wordStay ⟨i, by omega⟩).trans
    rw [descriptor.memory]
    exact h i small
  · intro address outside frameOutside
    rw [finalMem, mem]
    have valid := entry.outputEnd
    have base : (start.place.output + BitVec.ofNat 64 (24 + produced)).toNat = start.place.output.toNat + (24 + produced) := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 24 + produced < 2^64),
        Nat.mod_eq_of_lt (by omega : start.place.output.toNat + (24 + produced) < 2^64)]
    have noCopy (i : Nat) (small : i < len) : address ≠ copyAddress start.place.output (24 + produced + i) := by
      intro same
      apply outside
      rw [same]
      have pos : (copyAddress start.place.output (24 + produced + i)).toNat = start.place.output.toNat + (24 + produced + i) := by
        unfold copyAddress
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 24 + produced + i < 2^64),
          Nat.mod_eq_of_lt (by omega : start.place.output.toNat + (24 + produced + i) < 2^64)]
      change (start.place.output + BitVec.ofNat 64 (24 + produced)).toNat ≤ _ ∧
        _ + 1 ≤ (start.place.output + BitVec.ofNat 64 (24 + produced)).toNat + len
      rw [base, pos]
      omega
    rw [rawCopyCellsOutside _ _ _ _ _ noCopy, descriptor.memory, rawSetupMemory]
    have frame : start.place.frame ∈ start.place.mutable := by simp [Placement.mutable]
    have away (slot : Fin 16) (i : Nat) (small : i < 8) :
        address ≠ stackSlot start.place slot + BitVec.ofNat 64 i := by
      intro equal
      have slotArea := (stackRowAddress entry before.cpu sp slot).2.1
      exact frameOutside (equal.symm ▸ (Snappy.GetUncompressedLength.RISCV64.containedAt (entryMutable entry frame) slotArea small).2)
    exact (write64_cells_outside _ _ _ _ (away 13)).trans (write64_cells_outside _ _ _ _ (away 12))
  · intro i small
    have lenExact := bodySize start.place sourceFits
    have iLen : i < len := by rwa [lenExact] at small
    have bound := entry.outputEnd
    have fit : source + i < start.place.bytes.size := by omega
    rw [finalMem, mem, BitVec.add_assoc, ← BitVec.ofNat_add]
    have copiedByte := rawCopyRead (p := start.place) packed.memory source (24 + produced) len i (by omega) iLen
    refine copiedByte.trans ?_
    rw [show copyAddress start.place.data (source + i) = start.place.data + BitVec.ofNat 64 (source + i) from rfl,
      sourceByte entry packed _ fit]
    rw [getElem!_pos (bodyBytes start.place source len) i small]
    have insideExtract : i < (start.place.bytes.extract source (source + len)).size := small
    change (start.place.bytes[source + i]'fit).toBitVec =
      ((start.place.bytes.extract source (source + len))[i]'insideExtract).toBitVec
    rw [ByteArray.getElem_extract]

end Snappy.FrameUncompress.RISCV64

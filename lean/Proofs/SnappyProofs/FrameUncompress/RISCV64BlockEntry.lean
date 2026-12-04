import SnappyProofs.FrameUncompress.RISCV64BlockImage
import SnappyProofs.FrameUncompress.RISCV64BlockGrants
import SnappyProofs.FrameUncompress.RISCV64ReaderEntry

noncomputable section

namespace Snappy.FrameUncompress.RISCV64

open LeanRV64D SnappyProofs.RISCV64Scalar
open Snappy.ReadLength.RISCV64 (Region containsOffset separatedPoint)
open Snappy.GetUncompressedLength.RISCV64 (byteOffsetNat)
open Snappy.Uncompress.RISCV64 (containedRegionValid scanPerm)

set_option maxRecDepth 4096 in
theorem blockEntry {start : Invocation} (entry : Entry start) (cursor : Cursor start)
    {src size dst len : Nat} (ready : BlockReady start cursor src size dst len) :
    Snappy.UncompressBlock.RISCV64.Entry (blockInvocation cursor src size dst len) := by
  let p := start.place
  let child := blockPlacement p src size dst len
  let executable : Region := ⟨blockBase p.code, 304⟩
  have executableMem : executable ∈ p.executable := by simp [executable, p, Placement.executable]
  have inputMem : p.encoded ∈ p.borrowed := by simp [p, Placement.borrowed]
  have outputMem : p.outputBytes ∈ p.mutable := by simp [p, Placement.mutable]
  have frameMem : p.frame ∈ p.mutable := by simp [p, Placement.mutable]
  have frameValid := entryMutable entry frameMem
  have executeValid := entryExecutable entry executableMem
  have geo := blockGeometry entry ready
  have retNat : (p.code + 320#64).toNat = p.code.toNat + 320 :=
    byteOffsetNat (wrapperValid entry) (offset := 320) (by change 320 < 498; decide)
  have srcBase : child.source.base.toNat = p.data.toNat + src := by
    have h := entry.dataEnd
    change p.data.toNat + p.bytes.size < 2^64 at h
    have room := ready.sourceRange
    change src + size ≤ p.bytes.size at room
    change ((p.data + BitVec.ofNat 64 src).toNat) = p.data.toNat + src
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : src < 2^64)]
    exact Nat.mod_eq_of_lt (by omega)
  have dstBase : child.output.base.toNat = p.output.toNat + dst := by
    have h := entry.outputEnd
    change p.output.toNat + p.outputBytes.size < 2^64 at h
    have room := ready.outputRange
    change dst + len ≤ p.outputBytes.size at room
    change ((p.output + BitVec.ofNat 64 dst).toNat) = p.output.toNat + dst
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : dst < 2^64)]
    exact Nat.mod_eq_of_lt (by omega)
  refine
    { codeValid := executeValid
      sourceHeaderValid := containedRegionValid geo.sourceHeader frameValid
      outputHeaderValid := containedRegionValid geo.outputHeader frameValid
      sourceValid := containedRegionValid geo.source (entry.mapped _ (List.mem_append_left _ (List.mem_append_right _ inputMem)))
      outputValid := containedRegionValid geo.output (entryMutable entry outputMem)
      sourceHeaderSize := rfl
      outputHeaderSize := rfl
      sourceEnd := ?_
      outputEnd := ?_
      sourceAlignment := (stackRowAddress entry cursor.cpu ready.sp 10).2.2
      outputAlignment := (stackRowAddress entry cursor.cpu ready.sp 12).2.2
      codeAlignment := blockAligned entry
      linkAlignment := ?_
      stackAlignment := by change (cursor.cpu.reg 2).toNat % 16 = 0; rw [ready.sp]; exact entry.stackAlign
      linkOutside := ?_
      returnExecutable := ?_
      executable := (cursor.permissions.2.2 _ _).trans (entry.executable _ executableMem)
      separated := blockSeparated entry ready
      sourceArgument := ready.input
      outputArgument := ready.output
      sourcePointer := ready.sourcePtr
      outputPointer := ready.outputPtr
      sourceCount := ?_
      outputCount := ?_
      inputSize := ?_
      inputBytes := ?_
      image := blockImageLoaded entry cursor
      registers := cursor.registers
      ram := cursor.ram
      bare := cursor.bare entry
      decode := cursor.profile entry
      pc := ready.pc
      grants := blockGrants entry cursor ready }
  · change child.source.base.toNat + size < 2^64
    rw [srcBase]
    have a := entry.dataEnd
    change p.data.toNat + p.bytes.size < 2^64 at a
    have b := ready.sourceRange
    change src + size ≤ p.bytes.size at b
    omega
  · change child.output.base.toNat + len < 2^64
    rw [dstBase]
    have a := entry.outputEnd
    change p.output.toNat + p.outputBytes.size < 2^64 at a
    have b := ready.outputRange
    change dst + len ≤ p.outputBytes.size at b
    omega
  · change (cursor.cpu.reg 1).toNat % 2 = 0
    rw [ready.ra, retNat]
    have a := entry.codeAlign
    change p.code.toNat % 4 = 0 at a
    omega
  · change ¬executable.contains (cursor.cpu.reg 1) 1
    rw [ready.ra]
    intro inside
    change (blockBase p.code).toNat ≤ (p.code + 320#64).toNat ∧
      (p.code + 320#64).toNat + 1 ≤ (blockBase p.code).toNat + 304 at inside
    rw [retNat] at inside
    have base : blockBase p.code = p.code + (-2496#64) := by unfold blockBase; bv_omega
    rw [base, BitVec.toNat_add, show (-2496#64 : Addr).toNat = 2^64 - 2496 from by decide] at inside
    have codeBound := p.code.isLt
    omega
  · change cursor.memory.canExec (cursor.cpu.reg 1) 2 = true
    rw [ready.ra, cursor.permissions.2.2]
    have exec := entry.executable (⟨p.code, 500⟩ : Region) (by simp [p, Placement.executable])
    exact scanPerm (check := (·.x)) 320 2 178 exec
  · change cursor.memory.read64 (stackSlot p 10 + 8#64) = BitVec.ofNat 64 size
    rw [slotWordNext _ 10 (by decide)]
    exact ready.sourceLength
  · change cursor.memory.read64 (stackSlot p 12 + 8#64) = BitVec.ofNat 64 len
    rw [slotWordNext _ 12 (by decide)]
    exact ready.outputLength
  · change ((p.bytes.data.toList.drop src).take size).length = size
    rw [List.length_take, List.length_drop, Array.length_toList, Nat.min_eq_left]
    exact Nat.le_sub_of_add_le' ready.sourceRange
  · intro i valid
    change i < ((p.bytes.data.toList.drop src).take size).length at valid
    have small : i < size := by
      rw [List.length_take, List.length_drop] at valid
      omega
    have bound := ready.sourceRange
    have payload : src + i < p.bytes.size := by change src + size ≤ p.bytes.size at bound; omega
    change cursor.memory.read8 ((p.data + BitVec.ofNat 64 src) + BitVec.ofNat 64 i) = _
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, sourceByte entry cursor _ payload]
    congr 1
    have item : (readerPlacement p src size).bytes[i]? = some (((p.bytes.data.toList.drop src).take size)[i]'valid) :=
      List.getElem?_eq_some_iff.mpr ⟨valid, rfl⟩
    exact (getElem?_eq_some_iff.mp (readerBodyByte item)).2

end Snappy.FrameUncompress.RISCV64

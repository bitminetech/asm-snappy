import SnappyProofs.FrameUncompress.RISCV64Scope
import SnappyProofs.FrameUncompress.RISCV64BlockSetup

noncomputable section

namespace Snappy.FrameUncompress.RISCV64

open LeanRV64D SnappyProofs.RISCV64Scalar
open Snappy.ReadLength.RISCV64 (Region containsOffset separatedPoint)
open Snappy.Uncompress.RISCV64 (containedRegionValid disjointEnclosed)

abbrev BlockPlacement := Snappy.UncompressBlock.RISCV64.Placement
abbrev BlockInvocation := Snappy.UncompressBlock.RISCV64.Invocation

def blockPlacement (p : Placement) (src size dst len : Nat) : BlockPlacement :=
  ⟨blockBase p.code, ⟨stackSlot p 10, 16⟩, ⟨stackSlot p 12, 16⟩,
    ⟨p.data + BitVec.ofNat 64 src, size⟩, ⟨p.output + BitVec.ofNat 64 dst, len⟩,
    (p.bytes.data.toList.drop src).take size⟩

def blockInvocation {start : Invocation} (cursor : Cursor start) (src size dst len : Nat) : BlockInvocation :=
  ⟨blockPlacement start.place src size dst len, cursor.machine, cursor.cpu, cursor.memory⟩

structure BlockReady (start : Invocation) (cursor : Cursor start) (src size dst len : Nat) : Prop where
  pc : cursor.cpu.pc = blockBase start.place.code
  ra : cursor.cpu.reg 1 = start.place.code + 320#64
  sp : cursor.cpu.reg 2 = start.place.stack
  input : cursor.cpu.reg 10 = stackSlot start.place 10
  output : cursor.cpu.reg 11 = stackSlot start.place 12
  sourcePtr : cursor.memory.read64 (stackSlot start.place 10) = start.place.data + BitVec.ofNat 64 src
  sourceLength : cursor.memory.read64 (stackSlot start.place 11) = BitVec.ofNat 64 size
  outputPtr : cursor.memory.read64 (stackSlot start.place 12) = start.place.output + BitVec.ofNat 64 dst
  outputLength : cursor.memory.read64 (stackSlot start.place 13) = BitVec.ofNat 64 len
  sourceRange : src + size ≤ start.place.bytes.size
  outputRange : dst + len ≤ start.place.outputBytes.size

structure BlockGeometry (p : Placement) (child : BlockPlacement) : Prop where
  sourceHeader : p.frame.contains child.sourceHeader.base child.sourceHeader.size
  outputHeader : p.frame.contains child.outputHeader.base child.outputHeader.size
  source : p.encoded.contains child.source.base child.source.size
  output : p.outputBytes.contains child.output.base child.output.size

theorem blockGeometry {start : Invocation} (entry : Entry start) {cursor : Cursor start}
    {src size dst len : Nat} (ready : BlockReady start cursor src size dst len) :
    BlockGeometry start.place (blockPlacement start.place src size dst len) :=
  ⟨stackContained entry (offset := 80) (length := 16) (by decide),
    stackContained entry (offset := 96) (length := 16) (by decide),
    payloadContained entry ready.sourceRange, outputContained entry ready.outputRange⟩

theorem blockAligned {start : Invocation} (entry : Entry start) :
    (blockBase start.place.code).toNat % 4 = 0 := by
  have base : blockBase start.place.code = start.place.code + (-2496#64) := by
    change start.place.code - 2496#64 = _
    bv_omega
  rw [base, BitVec.toNat_add]
  change ((start.place.code.toNat + (-2496#64 : Addr).toNat) % (2^64)) % 4 = 0
  rw [Nat.mod_mod_of_dvd _ (by decide : 4 ∣ 2^64), Nat.add_mod, entry.codeAlign]
  decide

theorem blockHalfAligned {start : Invocation} (entry : Entry start) {offset : Nat} (even : offset % 2 = 0) :
    Sail.BitVec.access (blockBase start.place.code + BitVec.ofNat 64 offset) 0 = 0#1 := by
  have base2 : (blockBase start.place.code).toNat % 2 = 0 := by have := blockAligned entry; omega
  apply Snappy.ReadLength.RISCV64.pcEven_offset base2
  rw [BitVec.toNat_ofNat, Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 2^64), even]

private theorem symmetry {a b : Region} (apart : a.disjoint b) : b.disjoint a := by
  rcases apart with h | h | h | h
  · exact .inr (.inl h)
  · exact .inl h
  · exact .inr (.inr (.inr h))
  · exact .inr (.inr (.inl h))

theorem blockSeparated {start : Invocation} (entry : Entry start) {cursor : Cursor start}
    {src size dst len : Nat} (ready : BlockReady start cursor src size dst len) :
    let p := blockPlacement start.place src size dst len
    ∀ r ∈ [Snappy.UncompressBlock.RISCV64.codeRegion p.code, p.sourceHeader, p.outputHeader, p.source],
      p.output.disjoint r := by
  let child := blockPlacement start.place src size dst len
  have geo := blockGeometry entry ready
  dsimp only
  intro r member
  change r ∈ [Snappy.UncompressBlock.RISCV64.codeRegion child.code, child.sourceHeader, child.outputHeader, child.source] at member
  apply disjointEnclosed geo.output
  have outMember : start.place.outputBytes ∈ start.place.mutable := by simp [Placement.mutable]
  have stackOut : start.place.frame.disjoint start.place.outputBytes := by
    have h := entry.mutableSeparate
    unfold Placement.mutable at h
    exact (List.pairwise_cons.mp h).1 _ (by simp)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl
  · exact entry.writeSeparate _ outMember _ (List.mem_append_left _ (by
      simp [child, blockPlacement, Placement.executable, Snappy.UncompressBlock.RISCV64.codeRegion]))
  · exact symmetry (disjointEnclosed geo.sourceHeader stackOut)
  · exact symmetry (disjointEnclosed geo.outputHeader stackOut)
  · exact symmetry (disjointEnclosed geo.source (symmetry (entry.writeSeparate _ outMember start.place.encoded
      (List.mem_append_right _ (by simp [Placement.borrowed])))))

end Snappy.FrameUncompress.RISCV64

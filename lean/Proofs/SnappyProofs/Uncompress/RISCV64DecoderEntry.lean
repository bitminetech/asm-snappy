import SnappyProofs.Uncompress.RISCV64Result
import SnappyProofs.UncompressBlock.RISCV64Entry
import SnappyProofs.ReadLength

noncomputable section

namespace Snappy.Uncompress.RISCV64

open LeanRV64D LeanRV64D.Functions SnappyProofs.RISCV64Scalar
open Snappy.ReadLength.RISCV64 (Region containsOffset separatedPoint)
open Snappy.GetUncompressedLength.RISCV64 (PermissionsAgree byteOffsetNat containsSubregion scanPerm)

namespace Block
export Snappy.UncompressBlock.RISCV64 (Invocation View Entry Grants)
end Block

def decoderLayout (p : Placement) (n used : Nat) : Snappy.UncompressBlock.RISCV64.Placement :=
  ⟨decoderBase p.code, ⟨p.stackAt 80, 16⟩, ⟨p.stackAt 96, 16⟩, p.source used, p.destination n, p.bytes.drop used⟩

def decoderInvocation {start : Invocation} (cursor : Cursor start) (n used : Nat) : Block.Invocation :=
  ⟨decoderLayout start.place n used, ⟨cursor.machine, cursor.cpu, cursor.memory⟩⟩

structure DecodeReady (start : Invocation) (cursor : Cursor start) (n used : Nat) : Prop where
  pc : cursor.cpu.pc = decoderBase start.place.code
  sp : cursor.cpu.reg 2 = start.place.stack.base
  link : cursor.cpu.reg 1 = start.place.code + 98#64
  output : cursor.cpu.reg 9 = start.place.output
  sourceHeader : cursor.cpu.reg 10 = start.place.stackAt 80
  outputHeader : cursor.cpu.reg 11 = start.place.stackAt 96
  sourcePointer : cursor.memory.read64 (start.place.stackAt 80) = (start.place.source used).base
  sourceCount : cursor.memory.read64 (start.place.stackAt 88) = BitVec.ofNat 64 (start.place.source used).size
  outputPointer : cursor.memory.read64 (start.place.stackAt 96) = (start.place.destination n).base
  outputCount : cursor.memory.read64 (start.place.stackAt 104) = BitVec.ofNat 64 n
  fit : 24 + n ≤ start.place.capacity
  suffix : used ≤ start.place.bytes.length
  frame : FrameSaved start cursor.memory
  capacity : cursor.memory.read64 start.place.output = start.memory.read64 start.place.output

theorem containedRegionValid {small large : Region} (surrounds : large.contains small.base small.size)
    (valid : large.valid) : small.valid := by
  unfold Region.contains at surrounds
  unfold Region.valid at valid ⊢
  omega

theorem disjointEnclosed {small large other : Region} (surrounds : large.contains small.base small.size)
    (apart : large.disjoint other) : small.disjoint other := by
  unfold Region.disjoint at apart ⊢
  unfold Region.contains at surrounds
  rcases apart with noneOuter | noneOther | lower | upper
  · exact .inl (by omega)
  · exact .inr (.inl noneOther)
  · exact .inr (.inr (.inl (by omega)))
  · exact .inr (.inr (.inr (by omega)))

theorem suffixContained {start : Invocation} (entry : Entry start) {used : Nat}
    (fits : used ≤ start.place.bytes.length) :
    start.place.input.contains (start.place.source used).base (start.place.source used).size := by
  have len := entry.inputSize
  have endAt := entry.inputEnd
  have index : start.place.input.base.toNat + used < 2 ^ 64 := by omega
  change start.place.input.base.toNat ≤ (start.place.input.base + BitVec.ofNat 64 used).toNat ∧
    (start.place.input.base + BitVec.ofNat 64 used).toNat + (start.place.input.size - used) ≤
      start.place.input.base.toNat + start.place.input.size
  rw [BitVec.toNat_add, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : used < 2 ^ 64), Nat.mod_eq_of_lt index]
  omega

theorem destinationContained {start : Invocation} (entry : Entry start) {n : Nat}
    (fit : 24 + n ≤ start.place.capacity) :
    start.place.outputRegion.contains (start.place.destination n).base (start.place.destination n).size := by
  have endAt : start.place.output.toNat + max start.place.capacity 8 < 2 ^ 64 := entry.outputEnd
  have limit := Nat.le_max_left start.place.capacity 8
  unfold Placement.destination Region.contains
  change start.place.output.toNat ≤ (start.place.output + 24#64).toNat ∧
    (start.place.output + 24#64).toNat + n ≤ start.place.output.toNat + max start.place.capacity 8
  rw [BitVec.toNat_add]
  change start.place.output.toNat ≤ (start.place.output.toNat + 24) % (2 ^ 64) ∧
    (start.place.output.toNat + 24) % (2 ^ 64) + n ≤ start.place.output.toNat + max start.place.capacity 8
  rw [Nat.mod_eq_of_lt (by omega : start.place.output.toNat + 24 < 2 ^ 64)]
  omega

theorem decoderPermissions {start : Invocation} (c : Cursor start) (memory : Memory)
    (preserved : Snappy.UncompressBlock.RISCV64.PermissionsPreserved c.memory memory) :
    PermissionsAgree start.memory memory :=
  ⟨fun a n h => preserved.1 a n (c.permissions.1 a n h),
   fun a n => (preserved.2.1 a n).trans (c.permissions.2.1 a n),
   fun a n => (preserved.2.2 a n).trans (c.permissions.2.2 a n)⟩

theorem decoderGrants {start : Invocation} (entry : Entry start) (c : Cursor start) {n used : Nat}
    (state : DecodeReady start c n used) :
    Block.Grants (decoderInvocation c n used) := by
  have source := suffixContained entry state.suffix
  have dest := destinationContained entry state.fit
  have stack80 := stackWithin entry (offset := 80) (width := 16) (by decide) (by decide)
  have stack96 := stackWithin entry (offset := 96) (width := 16) (by decide) (by decide)
  refine ⟨?_, ?_, ?_⟩
  · intro machine memory a width system permissions owned sized
    apply entry.grants.read machine memory a width (c.system.trans system) (decoderPermissions c memory permissions) _ sized
    rcases owned with srcDesc | outDesc | input | output
    · exact .inr (.inr (.inl (containsSubregion stack80 srcDesc)))
    · exact .inr (.inr (.inl (containsSubregion stack96 outDesc)))
    · exact .inr (.inl (containsSubregion source input))
    · exact .inr (.inr (.inr (containsSubregion dest output)))
  · intro machine memory a system permissions owned
    exact entry.grants.write machine memory a 1 (c.system.trans system) (decoderPermissions c memory permissions)
      (.inr (containsSubregion dest owned)) (.inl rfl)
  · intro machine memory offset system permissions ram bound even
    exact entry.grants.decoder machine memory offset (c.system.trans system) (decoderPermissions c memory permissions)
      ram bound even

private theorem disjointSymm {a b : Region} (apart : a.disjoint b) : b.disjoint a := by
  rcases apart with x | x | x | x
  · exact .inr (.inl x)
  · exact .inl x
  · exact .inr (.inr (.inr x))
  · exact .inr (.inr (.inl x))

private theorem decoderImageStable {start : Invocation} (entry : Entry start) (cursor : Cursor start)
    (site : Snappy.Crc32c.RISCV64.Site) (known : site ∈ Snappy.UncompressBlock.RISCV64.sites) : Snappy.Crc32c.RISCV64.LoadedSite cursor.memory (decoderBase start.place.code + BitVec.ofNat 64 site.1) site := by
  have former := entry.decoderImage site known
  have size := Snappy.UncompressBlock.RISCV64.siteFits site known
  have bytes (width : Nat) (bound : site.1 + width ≤ 304) (i : Nat) (small : i < width) :
      cursor.memory.cells (decoderBase start.place.code + BitVec.ofNat 64 site.1 + BitVec.ofNat 64 i) =
        start.memory.cells (decoderBase start.place.code + BitVec.ofNat 64 site.1 + BitVec.ofNat 64 i) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    apply cursorExecutable entry cursor
    exact Or.inr (Or.inr (containsOffset entry.geometry.decoder (by change site.1 + i + 1 ≤ 304; omega) (by decide)))
  show (match site.2.1 with
    | .compressed word => cursor.memory.read16 (decoderBase start.place.code + BitVec.ofNat 64 site.1) = word
    | .base word => cursor.memory.read32 (decoderBase start.place.code + BitVec.ofNat 64 site.1) = word)
  change (match site.2.1 with
    | .compressed word => start.memory.read16 (decoderBase start.place.code + BitVec.ofNat 64 site.1) = word
    | .base word => start.memory.read32 (decoderBase start.place.code + BitVec.ofNat 64 site.1) = word) at former
  cases encoded : site.2.1 with
  | compressed word =>
    rw [encoded] at former size
    change site.1 + 2 ≤ 302 at size
    have low := bytes 2 (by omega) 0 (by decide)
    have high := bytes 2 (by omega) 1 (by decide)
    have unchanged : cursor.memory.read16 (decoderBase start.place.code + BitVec.ofNat 64 site.1) =
        start.memory.read16 (decoderBase start.place.code + BitVec.ofNat 64 site.1) := by
      simp only [Arm64.Memory.read16, Arm64.Memory.read8, low, high]
    exact unchanged.trans former
  | base word =>
    rw [encoded] at former size
    change site.1 + 4 ≤ 302 at size
    have low := bytes 4 (by omega) 0 (by decide)
    have middle := bytes 4 (by omega) 1 (by decide)
    have third := bytes 4 (by omega) 2 (by decide)
    have high := bytes 4 (by omega) 3 (by decide)
    have unchanged : cursor.memory.read32 (decoderBase start.place.code + BitVec.ofNat 64 site.1) =
        start.memory.read32 (decoderBase start.place.code + BitVec.ofNat 64 site.1) := by
      simp only [Arm64.Memory.read32, Arm64.Memory.read8, low, middle, third, high]
    exact unchanged.trans former

theorem prepareDecoder {start : Invocation} (entry : Entry start) (c : Cursor start) {n used : Nat}
    (state : DecodeReady start c n used) :
    Block.Entry (decoderInvocation c n used) := by
  have source := suffixContained entry state.suffix
  have dest := destinationContained entry state.fit
  have stack80 := stackWithin entry (offset := 80) (width := 16) (by decide) (by decide)
  have stack96 := stackWithin entry (offset := 96) (width := 16) (by decide) (by decide)
  refine {
    codeValid := entry.geometry.decoder
    sourceHeaderValid := containedRegionValid stack80 entry.stackValid
    outputHeaderValid := containedRegionValid stack96 entry.stackValid
    sourceValid := containedRegionValid source entry.inputValid
    outputValid := containedRegionValid dest entry.outputValid
    sourceHeaderSize := rfl
    outputHeaderSize := rfl
    sourceEnd := ?_
    outputEnd := ?_
    sourceAlignment := slotAlignment entry (by decide) (by decide)
    outputAlignment := slotAlignment entry (by decide) (by decide)
    codeAlignment := ?_
    linkAlignment := ?_
    stackAlignment := by change (c.cpu.reg 2).toNat % 16 = 0; rw [state.sp]; exact entry.stackAlign
    linkOutside := ?_
    returnExecutable := ?_
    executable := (c.permissions.2.2 _ _).trans entry.decoderExec
    separated := ?_
    sourceArgument := state.sourceHeader
    outputArgument := state.outputHeader
    sourcePointer := state.sourcePointer
    outputPointer := state.outputPointer
    sourceCount := ?_
    outputCount := ?_
    inputSize := by change (start.place.bytes.drop used).length = _; rw [List.length_drop, entry.inputSize]; rfl
    inputBytes := ?_
    image := fun site known => decoderImageStable entry c site known
    registers := c.registers
    ram := c.ram
    bare := cursorBare entry c
    decode := cursorProfile entry c
    pc := state.pc
    grants := decoderGrants entry c state }
  · have last := entry.inputEnd
    exact Nat.lt_of_le_of_lt source.2 last
  · have last := entry.outputEnd
    exact Nat.lt_of_le_of_lt dest.2 last
  · change (start.place.code - 1840#64).toNat % 4 = 0
    rw [BitVec.sub_eq_add_neg, BitVec.toNat_add, Nat.mod_mod_of_dvd _ (by decide : 4 ∣ 2 ^ 64),
      Nat.add_mod, entry.codeAlign]
    rfl
  · change (c.cpu.reg 1).toNat % 2 = 0
    rw [state.link]
    have value := byteOffsetNat entry.geometry.wrapper (offset := 98) (by change 98 < 140; decide)
    change (start.place.code + 98#64).toNat = start.place.code.toNat + 98 at value
    rw [value]
    have alignment := entry.codeAlign
    omega
  · change ¬(decoderCode start.place.code).contains (c.cpu.reg 1) 1
    rw [state.link]
    intro inside
    exact separatedPoint entry.geometry.wrapDecoder
      (containsOffset entry.geometry.wrapper (offset := 98) (width := 1) (by change 98 + 1 ≤ 140; decide) (by decide)) inside
  · change c.memory.canExec (c.cpu.reg 1) 2 = true
    rw [state.link, c.permissions.2.2]
    exact scanPerm (check := (·.x)) 98 2 40 entry.wrapperExec
  · intro borrowed member
    change (start.place.destination n).disjoint borrowed
    apply disjointEnclosed dest
    simp only [decoderInvocation, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl
    · exact entry.outputSeparate _ (by simp [decoderCode, decoderLayout])
    · exact disjointSymm (disjointEnclosed stack80 (entry.stackSeparate _ (by simp)))
    · exact disjointSymm (disjointEnclosed stack96 (entry.stackSeparate _ (by simp)))
    · exact disjointSymm (disjointEnclosed source (disjointSymm (entry.outputSeparate _ (by simp [decoderCode]))))
  · change c.memory.read64 (start.place.stackAt 80 + 8#64) = _
    rw [stackAt_add start.place 80 8]
    exact state.sourceCount
  · change c.memory.read64 (start.place.stackAt 96 + 8#64) = _
    rw [stackAt_add start.place 96 8]
    exact state.outputCount
  · intro i inside
    have small : i < (start.place.bytes.drop used).length := inside
    have fit : used + i < start.place.bytes.length := by rw [List.length_drop] at small; omega
    change c.memory.read8 ((start.place.input.base + BitVec.ofNat 64 used) + BitVec.ofNat 64 i) = _
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    have byte := payloadByte entry c (i := used + i) (b := start.place.bytes[used + i]'fit)
      (by rw [List.getElem?_eq_getElem fit])
    rw [byte]
    congr 1
    exact (List.getElem_drop (xs := start.place.bytes)).symm

theorem capacityInOutput {start : Invocation} (entry : Entry start) {i : Nat} (small : i < 8) :
    start.place.outputRegion.contains (start.place.output + BitVec.ofNat 64 i) 1 :=
  containsOffset entry.outputValid (by have := Nat.le_max_right start.place.capacity 8; change i + 1 ≤ max _ _; omega)
    (by decide)

theorem capacityOutsideStack {start : Invocation} (entry : Entry start) {i : Nat} (small : i < 8) :
    ¬start.place.stack.contains (start.place.output + BitVec.ofNat 64 i) 1 :=
  fun overlap => separatedPoint (entry.stackSeparate start.place.outputRegion (by simp)) overlap
    (capacityInOutput entry small)

theorem outsideDestination {start : Invocation} (entry : Entry start) {n i : Nat}
    (fit : 24 + n ≤ start.place.capacity) (small : i < 8) :
    ¬(start.place.destination n).contains (start.place.output + BitVec.ofNat 64 i) 1 := by
  have extent : 24 ≤ start.place.outputRegion.size := Nat.le_trans (by omega : 24 ≤ start.place.capacity) (Nat.le_max_left _ _)
  have endAt := entry.outputEnd
  have low := byteOffsetNat entry.outputValid (offset := i) (by omega)
  unfold Region.contains Placement.destination
  change ¬((start.place.output + 24#64).toNat ≤ (start.place.output + BitVec.ofNat 64 i).toNat ∧
    (start.place.output + BitVec.ofNat 64 i).toNat + 1 ≤ (start.place.output + 24#64).toNat + n)
  change (start.place.output + BitVec.ofNat 64 i).toNat = start.place.output.toNat + i at low
  rw [low]
  have high : (start.place.output + 24#64).toNat = start.place.output.toNat + 24 := by
    rw [BitVec.toNat_add]
    change (start.place.output.toNat + 24) % (2 ^ 64) = _
    apply Nat.mod_eq_of_lt
    change start.place.output.toNat + start.place.outputRegion.size < 2 ^ 64 at endAt
    omega
  rw [high]
  omega

end Snappy.Uncompress.RISCV64

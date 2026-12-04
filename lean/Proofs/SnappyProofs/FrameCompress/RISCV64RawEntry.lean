import SnappyProofs.FrameCompress.RISCV64RawGrants
import SnappyProofs.FrameCompress.RISCV64Expected

noncomputable section

set_option maxRecDepth 18000
set_option maxHeartbeats 12000000
set_option linter.unusedSimpArgs false

namespace Snappy.FrameCompress.RISCV64
open LeanRV64D SnappyProofs.RISCV64Scalar
open Snappy.Compress.RISCV64
open Snappy.ReadLength.RISCV64 (Region)
open Snappy.GetUncompressedLength.RISCV64 (byteOffsetNat containsSubregion)

theorem enclosed_valid {a b : Region} (enclosed : a.contains b.base b.size) (valid : a.valid) : b.valid := by
  unfold Region.contains Region.valid at *
  omega

theorem disjoint_symm {a b : Region} (apart : a.disjoint b) : b.disjoint a := by
  unfold Region.disjoint at *
  rcases apart with a | b | before | after
  · exact .inr (.inl a)
  · exact .inl b
  · exact .inr (.inr (.inr before))
  · exact .inr (.inr (.inl after))

theorem enclosed_apart {a b x y : Region} (one : a.contains x.base x.size) (two : b.contains y.base y.size)
    (apart : a.disjoint b) : x.disjoint y := by
  unfold Region.contains Region.disjoint at *
  rcases apart with aEmpty | bEmpty | before | after
  · exact .inl (by omega)
  · exact .inr (.inl (by omega))
  · exact .inr (.inr (.inl (by omega)))
  · exact .inr (.inr (.inr (by omega)))

theorem raw_entry {s : Invocation} (entry : Entry rawImage s) {cur : Cursor s} {position width : Nat}
    (ready : RawReady s cur position width) : Encoder.Entry rawImage (rawCall cur position width) := by
  let child := rawCall cur position width
  have geo := rawGeometry entry ready
  have validInput := entry.valid s.place.input (by simp)
  have validScratch := entry.valid s.place.scratch (by simp)
  have validFull := entry.valid s.place.fullStack (by simp)
  have childTable := containsSubregion geo.scratch geo.table
  have childTarget := containsSubregion geo.scratch geo.target
  have pairs := entry.separate
  change [s.place.wrapperPC, s.place.crcPC, s.place.rawPC rawImage, s.place.input, s.place.output, s.place.scratch,
    s.place.fullStack, s.place.crcTable].Pairwise Region.disjoint at pairs
  have resources := (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp pairs).2).2).2
  have siblings := List.pairwise_cons.mp resources
  have inputScratch := siblings.1 s.place.scratch (by simp)
  have inputStack := siblings.1 s.place.fullStack (by simp)
  have scratchStack := (List.pairwise_cons.mp (List.pairwise_cons.mp siblings.2).2).1 s.place.fullStack (by simp)
  have wholeRaw : (rawImage.region child.code).contains (rawImage.region child.code).base (rawImage.region child.code).size :=
    ⟨Nat.le_refl _, Nat.le_refl _⟩
  have outCode {r parent : Region} (inside : parent.contains r.base r.size)
      (listed : parent ∈ [s.place.input,s.place.output,s.place.scratch,s.place.fullStack]) :
      r.disjoint (rawImage.region child.code) := by
    have split := entry.codeDataSeparate (s.place.rawCode rawImage) (by simp [Placement.executable]) parent listed
    exact enclosed_apart inside wholeRaw (disjoint_symm split)
  have codeFit (row : Snappy.Crc32c.RISCV64.Site) (seen : row ∈ rawImage.sites) :
      row.1 + row.2.1.bytes.length ≤ rawImage.extent := by
    have widths := (Snappy.CompressBlock.RISCV64.site_fits seen).2
    change row.offset + row.encoding.bytes.length ≤ 1058
    omega
  have alignStack (offset : Nat) (fits : offset < 112) (aligned : offset % 8 = 0) :
      (s.place.stackAt offset).toNat % 8 = 0 := by
    change (s.place.stack.base + BitVec.ofNat 64 offset).toNat % 8 = 0
    rw [byteOffsetNat (stackValid entry) fits, Nat.add_mod, aligned]
    have base := entry.alignment.2.1
    change (s.place.stackBase.toNat % 8 + 0) % 8 = 0
    omega
  refine {
    exec := leafLoaded entry cur codeFit
    regions := ?_
    separate := ?_
    cursorScratch := enclosed_apart geo.cursor childTable (disjoint_symm scratchStack)
    cursorTarget := enclosed_apart geo.cursor childTarget (disjoint_symm scratchStack)
    scratchTarget := geo.tableTarget
    stackSeparate := ?_
    stackUnderflow := ?_
    codeAlign := ?_
    scratchEnd := ?_
    scratchAlign := ?_
    spanAlign := alignStack 80 (by decide) (by decide)
    cursorAlign := alignStack 104 (by decide) (by decide)
    stackAlign := ?_
    count := ?_
    linkOutside := ?_
    linkAligned := ?_
    pc := ready.pc
    arguments := ready.arguments
    span := ?_
    output := ready.cursor
    bytes := ?_
    registers := cur.registers
    ram := cur.ram
    bare := entry.bare.after cur.system
    decode := cursorProfile entry cur
    grants := rawGrants entry cur ready }
  · intro region listed
    change region ∈ [rawImage.region child.code, child.spanRegion, child.inputRegion, child.cursorRegion,
      child.scratchRegion, child.targetRegion, child.stackRegion] at listed
    simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
    rcases listed with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact codeInside entry
    · exact enclosed_valid geo.descriptor validFull
    · exact enclosed_valid geo.input validInput
    · exact enclosed_valid geo.cursor validFull
    · exact enclosed_valid childTable validScratch
    · exact enclosed_valid childTarget validScratch
    · exact enclosed_valid geo.stack validFull
  · intro dst dstMember region regionMember
    change dst ∈ [child.cursorRegion, child.scratchRegion, child.targetRegion, child.stackRegion] at dstMember
    change region ∈ [rawImage.region child.code, child.spanRegion, child.inputRegion] at regionMember
    simp only [List.mem_cons, List.not_mem_nil, or_false] at dstMember regionMember
    rcases dstMember with rfl | rfl | rfl | rfl
    · rcases regionMember with rfl | rfl | rfl
      · exact outCode geo.cursor (by simp)
      · exact geo.cursorDescriptor
      · exact enclosed_apart geo.cursor geo.input (disjoint_symm inputStack)
    · rcases regionMember with rfl | rfl | rfl
      · exact outCode childTable (by simp)
      · exact enclosed_apart childTable geo.descriptor scratchStack
      · exact enclosed_apart childTable geo.input (disjoint_symm inputScratch)
    · rcases regionMember with rfl | rfl | rfl
      · exact outCode childTarget (by simp)
      · exact enclosed_apart childTarget geo.descriptor scratchStack
      · exact enclosed_apart childTarget geo.input (disjoint_symm inputScratch)
    · rcases regionMember with rfl | rfl | rfl
      · exact outCode geo.stack (by simp)
      · exact geo.stackDescriptor
      · exact enclosed_apart geo.stack geo.input (disjoint_symm inputStack)
  · intro region listed
    change region ∈ [child.cursorRegion, child.scratchRegion, child.targetRegion] at listed
    simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
    rcases listed with rfl | rfl | rfl
    · exact geo.stackCursor
    · exact enclosed_apart geo.stack childTable (disjoint_symm scratchStack)
    · exact enclosed_apart geo.stack childTarget (disjoint_symm scratchStack)
  · change 96 ≤ (cur.cpu.reg 2).toNat
    rw [ready.stack]
    exact entry.stackBefore
  · change (blockBase s.place.code).toNat % 4 = 0
    unfold blockBase
    rw [BitVec.sub_eq_add_neg, BitVec.toNat_add, Nat.mod_mod_of_dvd _ (by decide : 4 ∣ 2 ^ 64),
      Nat.add_mod, entry.alignment.1]
    rfl
  · change (s.place.scratch.base + 8#64).toNat + 32768 < 2 ^ 64
    have cap := entry.scratchGeometric.2
    have roomy := ready.space.1
    have bound := entry.native s.place.scratch (by simp)
    unfold NativeExtent at bound
    rw [byteOffsetNat validScratch (by omega : 8 < s.place.scratch.size)]
    omega
  · change (s.place.scratch.base + 8#64).toNat % 8 = 0
    have cap := entry.scratchGeometric.2
    have roomy := ready.space.1
    rw [byteOffsetNat validScratch (by omega : 8 < s.place.scratch.size), Nat.add_mod, entry.alignment.2.2.2.2]
  · change (cur.cpu.reg 2).toNat % 16 = 0
    rw [ready.stack]
    exact entry.alignment.2.1
  · change child.input.length ≤ 65536
    rw [raw_input_length ready]
    exact ready.widthRange.2
  · intro h
    have relative : (s.place.code + 208#64) - blockBase s.place.code = 1824#64 := by
      unfold blockBase
      bv_omega
    change (rawImage.region (blockBase s.place.code)).contains (cur.cpu.reg 1) 1 at h
    rw [ready.returnPC] at h
    change (blockBase s.place.code).toNat ≤ (s.place.code + 208#64).toNat ∧
      (s.place.code + 208#64).toNat + 1 ≤ (blockBase s.place.code).toNat + 1058 at h
    have difference := congrArg BitVec.toNat relative
    rw [BitVec.toNat_sub_of_le (by exact h.1)] at difference
    change _ = 1824 at difference
    omega
  · change (cur.cpu.reg 1).toNat % 2 = 0
    rw [ready.returnPC, BitVec.toNat_add, Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 2 ^ 64), Nat.add_mod]
    have base := entry.alignment.1
    change (s.place.code.toNat % 2 + 0) % 2 = 0
    omega
  · refine ⟨ready.descriptor, ?_⟩
    change (cur.memory.read64 (s.place.stackAt 80 + 8#64)).toNat = child.input.length
    have offset : s.place.stackAt 80 + 8#64 = s.place.stackAt 88 := by
      unfold Placement.stackAt
      rw [BitVec.add_assoc]
      rfl
    change (cur.memory.read64 (s.place.stackAt 80 + 8#64)).toNat = (rawCall cur position width).input.length
    rw [offset, ready.count, raw_input_length ready]
  · intro i byte found
    change ((s.place.bytes.drop position).take width)[i]? = some byte at found
    have fits : i < width := by
      have bound := (List.getElem?_eq_some_iff.mp found).1
      rw [List.length_take] at bound
      omega
    rw [List.getElem?_take_of_lt fits, List.getElem?_drop] at found
    change cur.memory.read8 (chunkAddress s.place position + BitVec.ofNat 64 i) = _
    rw [chunkAddress, BitVec.add_assoc, BitVec.ofNat_add_ofNat]
    exact inputByte entry cur found

end Snappy.FrameCompress.RISCV64

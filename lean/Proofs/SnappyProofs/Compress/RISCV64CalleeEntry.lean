import SnappyProofs.Compress.RISCV64CalleeGeometry

noncomputable section

set_option maxHeartbeats 5000000
set_option maxRecDepth 8000

namespace Snappy.Compress.RISCV64

open LeanRV64D SnappyProofs.RISCV64Scalar
open Snappy.ReadLength.RISCV64 (Region)
open Snappy.GetUncompressedLength.RISCV64 (byteOffsetNat containsSubregion)

structure RawLayout (raw : Encoder.Image) : Prop where
  extent : raw.extent = 1058
  sitesFit : ∀ site ∈ raw.sites, site.1 + site.2.1.bytes.length ≤ raw.pcExtent

theorem RawLayout.wellFormed {raw : Encoder.Image} (layout : RawLayout raw) : raw.WellFormed := by
  refine ⟨by rw [layout.extent]; decide, ?_⟩
  intro row present
  have fits := layout.sitesFit row present
  have width : 0 < row.2.1.bytes.length := by
    cases row.2.1 <;> first | exact (by decide : 0 < 2) | exact (by decide : 0 < 4)
  omega

theorem apartSymm {a b : Region} (apart : a.disjoint b) : b.disjoint a := by
  rcases apart with x | x | x | x
  · exact .inr (.inl x)
  · exact .inl x
  · exact .inr (.inr (.inr x))
  · exact .inr (.inr (.inl x))

theorem apartEnclosed {a b x y : Region} (first : a.contains x.base x.size)
    (second : b.contains y.base y.size) (apart : a.disjoint b) : x.disjoint y :=
  apartSymm (disjointEnclosed second (apartSymm (disjointEnclosed first apart)))

theorem allocationPairs {start : Invocation} {raw : Encoder.Image} (entry : Entry raw start) :
    [start.place.input, start.place.output, start.place.scratch, start.place.fullStack].Pairwise Region.disjoint := by
  have all := entry.separate
  change [start.place.wrapperPC, start.place.sizePC, start.place.rawPC raw,
    start.place.input, start.place.output, start.place.scratch, start.place.fullStack].Pairwise Region.disjoint at all
  exact (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp all).2).2).2

theorem tableWithin {start : Invocation} {raw : Encoder.Image} (entry : Entry raw start)
    (enough : 32776 ≤ start.place.scratchCapacity) :
    start.place.scratch.contains start.place.scratchTable.base start.place.scratchTable.size := by
  have capacity := entry.scratchGeometric.2
  exact Snappy.ReadLength.RISCV64.containsOffset (entry.valid start.place.scratch (by simp))
    (by change 8 + 32768 ≤ start.place.scratch.size; omega) (by decide : 0 < 32768)

theorem encoderLinkOutside {start : Invocation} {raw : Encoder.Image} (layout : RawLayout raw)
    (cur : Cursor start) (args : EncoderArgs start.place cur.cpu) :
    ¬ (raw.region (encoderBase start.place.code)).contains (cur.cpu.reg 1) 1 := by
  intro inside
  have relative : (start.place.code + 166#64) - encoderBase start.place.code = 1286#64 := by
    let a := start.place.code
    change a + 166#64 - (a - 1120#64) = _
    apply (BitVec.add_left_inj (a - 1120#64)).mp
    rw [BitVec.sub_add_cancel, BitVec.sub_eq_add_neg]
    calc
      a + 166#64 = a + (1286#64 + (-1120#64)) := by rfl
      _ = 1286#64 + (a + (-1120#64)) := by ac_rfl
  rw [args.continuation] at inside
  change (encoderBase start.place.code).toNat ≤ (start.place.code + 166#64).toNat ∧
    (start.place.code + 166#64).toNat + 1 ≤ (encoderBase start.place.code).toNat + raw.extent at inside
  have offset := congrArg BitVec.toNat relative
  rw [BitVec.toNat_sub_of_le inside.1] at offset
  rw [layout.extent] at inside
  change (start.place.code + 166#64).toNat - (encoderBase start.place.code).toNat = 1286 at offset
  omega

theorem encoderPlacement {start : Invocation} {raw : Encoder.Image} (entry : Entry raw start)
    (layout : RawLayout raw) (cur : Cursor start) (processed written : Nat)
    (shape : Transfer start (encoderCall start cur processed written))
    (args : EncoderArgs start.place cur.cpu) (regs : SuccessRegisters start.place cur.cpu)
    (remaining : processed < start.place.bytes.length)
    (accepted : requiredCapacity start.place ≤ start.place.outputCapacity)
    (span : cur.memory.read64 (start.place.stackAt 88) = chunkPointer start.place processed ∧
      cur.memory.read64 (start.place.stackAt 96) = BitVec.ofNat 64 (chunkSize start.place processed))
    (cursor : cur.memory.read64 (start.place.stackAt 80) = start.place.outputPayload.base + BitVec.ofNat 64 written)
    (bytes : ∀ i b, (encoderCall start cur processed written).input[i]? = some b →
      cur.memory.read8 (chunkPointer start.place processed + BitVec.ofNat 64 i) = b.toBitVec) :
    Encoder.Entry raw (encoderCall start cur processed written) := by
  let call := encoderCall start cur processed written
  have callSource : start.place.input.contains call.inputRegion.base call.inputRegion.size :=
    containsSubregion (inputPayloadWithin entry (by omega)) shape.input
  have callTarget : start.place.output.contains call.targetRegion.base call.targetRegion.size :=
    containsSubregion (outputPayloadWithin entry accepted) shape.target
  have callScratch : start.place.scratch.contains call.scratchRegion.base call.scratchRegion.size := by
    rw [shape.scratch]
    exact tableWithin entry shape.scratchReady
  have stackValid := entry.valid start.place.fullStack (by simp)
  have rv : ∀ row ∈ raw.sites, row.1 + row.2.1.bytes.length ≤ raw.extent := by
    intro row listed
    exact Nat.le_trans (layout.sitesFit row listed) (Nat.sub_le _ _)
  have pairs := allocationPairs entry
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false] at pairs
  have outInput := apartSymm (pairs.1 _ (.inl rfl))
  have scratchInput := apartSymm (pairs.1 _ (.inr (.inl rfl)))
  have stackInput := apartSymm (pairs.1 _ (.inr (.inr rfl)))
  have outScratch := pairs.2.1 start.place.scratch (.inl rfl)
  have outStack := pairs.2.1 start.place.fullStack (.inr rfl)
  have scratchStack := pairs.2.2.1 start.place.fullStack rfl
  have cut (offset : Nat) (small : offset < 112) : (start.place.stackAt offset).toNat = start.place.stackBase.toNat + offset :=
    byteOffsetNat (Snappy.Compress.RISCV64.stackValid entry) small
  have separation : call.cursorRegion.disjoint call.spanRegion := by
    change Region.disjoint ⟨start.place.stackAt 80, 8⟩ ⟨start.place.stackAt 88, 16⟩
    exact .inr (.inr (.inl (by
      change (start.place.stackAt 80).toNat + 8 ≤ (start.place.stackAt 88).toNat
      rw [cut 80 (by decide), cut 88 (by decide)]; omega)))
  have childStart : call.stackRegion.base.toNat = start.place.stackBase.toNat - 96 := by
    change (cur.cpu.reg 2#5 - 96#64).toNat = _
    have saved : cur.cpu.reg 2#5 = start.place.stackBase := regs.stack
    rw [saved]
    exact BitVec.toNat_sub_of_le (by change 96 ≤ start.place.stackBase.toNat; exact entry.stackBefore)
  have stackSpace := entry.stackBefore
  have spanFrame : call.stackRegion.disjoint call.spanRegion := by
    refine .inr (.inr (.inl ?_))
    change call.stackRegion.base.toNat + 96 ≤ (start.place.stackAt 88).toNat
    rw [childStart, cut 88 (by decide)]
    omega
  have cursorFrame : call.stackRegion.disjoint call.cursorRegion := by
    refine .inr (.inr (.inl ?_))
    change call.stackRegion.base.toNat + 96 ≤ (start.place.stackAt 80).toNat
    rw [childStart, cut 80 (by decide)]
    omega
  have notCode {dst outside : Region} (inside : outside.contains dst.base dst.size)
      (listed : outside ∈ [start.place.input, start.place.output, start.place.scratch, start.place.fullStack]) :
      dst.disjoint (raw.region call.code) :=
    disjointEnclosed inside (apartSymm (entry.codeDataSeparate _ rawListed outside listed))
  refine {
    exec := leafLoaded entry cur rv
    regions := ?_
    separate := ?_
    cursorScratch := apartEnclosed shape.cursor callScratch (apartSymm scratchStack)
    cursorTarget := apartEnclosed shape.cursor callTarget (apartSymm outStack)
    scratchTarget := apartEnclosed callScratch callTarget (apartSymm outScratch)
    stackSeparate := ?_
    stackUnderflow := ?_
    codeAlign := ?_
    spanAlign := stackSlotAligned entry (by decide : 88 < 112) (by decide)
    cursorAlign := stackSlotAligned entry (by decide : 80 < 112) (by decide)
    scratchEnd := ?_
    scratchAlign := ?_
    stackAlign := ?_
    count := ?_
    linkOutside := encoderLinkOutside layout cur args
    linkAligned := ?_
    pc := args.pc
    arguments := ⟨args.span, args.table, args.cursor⟩
    span := ?_
    output := cursor
    bytes := bytes
    registers := cur.registers
    ram := cur.ram
    bare := entry.bare.after cur.system
    decode := cursorProfile entry cur
    grants := calleeGrants entry cur processed written shape
  }
  · intro region listed
    change region ∈ [raw.region call.code, call.spanRegion, call.inputRegion, call.cursorRegion,
      call.scratchRegion, call.targetRegion, call.stackRegion] at listed
    simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
    rcases listed with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact codeInside entry
    · exact containedRegionValid shape.descriptor stackValid
    · exact containedRegionValid callSource (entry.valid start.place.input (by simp))
    · exact containedRegionValid shape.cursor stackValid
    · exact containedRegionValid callScratch (entry.valid start.place.scratch (by simp))
    · exact containedRegionValid callTarget (entry.valid start.place.output (by simp))
    · exact containedRegionValid shape.stack stackValid
  · intro destination dstMember region regionMember
    change destination ∈ [call.cursorRegion, call.scratchRegion, call.targetRegion, call.stackRegion] at dstMember
    change region ∈ [raw.region call.code, call.spanRegion, call.inputRegion] at regionMember
    simp only [List.mem_cons, List.not_mem_nil, or_false] at dstMember regionMember
    rcases dstMember with rfl | rfl | rfl | rfl
    · rcases regionMember with rfl | rfl | rfl
      · exact notCode shape.cursor (by simp)
      · exact separation
      · exact apartEnclosed shape.cursor callSource stackInput
    · rcases regionMember with rfl | rfl | rfl
      · exact notCode callScratch (by simp)
      · exact apartEnclosed callScratch shape.descriptor scratchStack
      · exact apartEnclosed callScratch callSource scratchInput
    · rcases regionMember with rfl | rfl | rfl
      · exact notCode callTarget (by simp)
      · exact apartEnclosed callTarget shape.descriptor outStack
      · exact apartEnclosed callTarget callSource outInput
    · rcases regionMember with rfl | rfl | rfl
      · exact notCode shape.stack (by simp)
      · exact spanFrame
      · exact apartEnclosed shape.stack callSource stackInput
  · intro destination member
    change destination ∈ [call.cursorRegion, call.scratchRegion, call.targetRegion] at member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl
    · exact cursorFrame
    · exact apartEnclosed shape.stack callScratch (apartSymm scratchStack)
    · exact apartEnclosed shape.stack callTarget (apartSymm outStack)
  · change 96 ≤ (cur.cpu.reg 2).toNat
    rw [regs.stack]
    exact entry.stackBefore
  · change (encoderBase start.place.code).toNat % 4 = 0
    unfold encoderBase
    rw [BitVec.sub_eq_add_neg, BitVec.toNat_add, Nat.mod_mod_of_dvd _ (by decide : 4 ∣ 2 ^ 64), Nat.add_mod,
      entry.alignment.1]
    rfl
  · change (start.place.scratch.base + BitVec.ofNat 64 8).toNat + 32768 < 2 ^ 64
    have limit := entry.scratchGeometric.2
    have enough := shape.scratchReady
    have strict := entry.scratchEnd
    rw [byteOffsetNat (entry.valid start.place.scratch (by simp)) (by omega : 8 < start.place.scratch.size)]
    omega
  · change (start.place.scratch.base + BitVec.ofNat 64 8).toNat % 8 = 0
    have limit := entry.scratchGeometric.2
    have generous := shape.scratchReady
    rw [byteOffsetNat (entry.valid start.place.scratch (by simp)) (by omega : 8 < start.place.scratch.size),
      Nat.add_mod, entry.alignment.2.2.2.2]
  · change (cur.cpu.reg 2).toNat % 16 = 0
    rw [regs.stack]
    exact entry.alignment.2.1
  · change ((start.place.bytes.drop processed).take (chunkSize start.place processed)).length ≤ 65536
    rw [chunkLength]
    exact Nat.min_le_right _ _
  · change ((cur.cpu.reg 1).toNat % 2 = 0)
    rw [args.continuation, BitVec.toNat_add, Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 2 ^ 64), Nat.add_mod]
    have base := entry.alignment.1
    change (start.place.code.toNat % 2 + 0) % 2 = 0
    omega
  · refine ⟨span.1, ?_⟩
    change (cur.memory.read64 (start.place.stackAt 88 + 8#64)).toNat =
      ((start.place.bytes.drop processed).take (chunkSize start.place processed)).length
    have offset : start.place.stackAt 88 + 8#64 = start.place.stackAt 96 := stackAt_add _ 88 8
    have len : chunkSize start.place processed ≤ 65536 := Nat.min_le_right _ _
    rw [offset, span.2, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), chunkLength]

end Snappy.Compress.RISCV64

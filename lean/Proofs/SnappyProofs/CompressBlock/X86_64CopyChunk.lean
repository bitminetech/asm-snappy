import SnappyProofs.CompressBlock.X86_64TagStores

namespace Snappy.CompressBlock.X86_64

open X86

def copyTwoMemory (m : Mem) (dest tag distance : Val) : Mem :=
  ((m.write dest (tag.setWidth 8)).write (dest + 1) (distance.setWidth 8)).write
    (dest + 2) ((distance >>> (8 : Nat)).setWidth 8)

theorem copyTwo_frame (m : Mem) (dest tag distance loc : Val) (outside : ¬ContainsByte dest 3 loc) :
    (copyTwoMemory m dest tag distance).read loc = m.read loc := by
  have distinct (i : Nat) (hi : i < 3) : loc ≠ dest + BitVec.ofNat 64 i :=
    fun equal => outside ⟨i, hi, equal⟩
  have d2 : loc ≠ dest + 2 := distinct 2 (by omega)
  have d1 : loc ≠ dest + 1 := distinct 1 (by omega)
  have d0 : loc ≠ dest := fun same => distinct 0 (by omega) (by simpa using same)
  simp only [copyTwoMemory, Mem.read_write_ne _ _ _ _ d2, Mem.read_write_ne _ _ _ _ d1,
    Mem.read_write_ne _ _ _ _ d0]

theorem copyTwo_contents (m : Mem) (dest tag distance : Val) :
    (copyTwoMemory m dest tag distance).read dest = tag.setWidth 8 ∧
    (copyTwoMemory m dest tag distance).read (dest + 1) = distance.setWidth 8 ∧
    (copyTwoMemory m dest tag distance).read (dest + 2) = (distance >>> (8 : Nat)).setWidth 8 := by
  have d01 : dest ≠ dest + 1 := by bv_omega
  have d02 : dest ≠ dest + 2 := by bv_omega
  have d12 : dest + 1 ≠ dest + 2 := by bv_omega
  simp only [copyTwoMemory, Mem.read_write_ne _ _ _ _ d02, Mem.read_write_ne _ _ _ _ d01,
    Mem.read_write_ne _ _ _ _ d12, Mem.read_write_same, and_self]

private theorem outputTail_disjoint {base dst : Val}
    (disjoint : ∀ i < 864, ¬ ContainsByte dst 3 (base + BitVec.ofNat 64 i)) :
    ∀ i < 864, ¬ ContainsByte (dst + 1) 2 (base + BitVec.ofNat 64 i) := by
  intro i hi
  rintro ⟨j, hj, eq⟩
  apply disjoint i hi
  refine ⟨1 + j, by omega, ?_⟩
  change _ = dst + BitVec.ofNat 64 1 + BitVec.ofNat 64 j at eq
  rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat] at eq
  exact eq

private theorem outputHead_disjoint {base dst : Val}
    (disjoint : ∀ i < 864, ¬ ContainsByte dst 3 (base + BitVec.ofNat 64 i)) :
    ∀ i < 864, ¬ ContainsByte dst 1 (base + BitVec.ofNat 64 i) := by
  intro i hi
  rintro ⟨j, hj, eq⟩
  exact disjoint i hi ⟨j, by omega, eq⟩

/-- A fetched tag store writes a tag followed by the
little-endian low sixteen bits of a register. -/
theorem emit_tag_and_word_observed {s : Cpu} {base : Val} {offset : Nat}
    (tag : TagSource) (headLength : Nat) (source : GPR) (byteSite wordSite advanceSite : Site)
    (byteLinked : siteAt byteSite.offset = some byteSite)
    (wordLinked : siteAt wordSite.offset = some wordSite)
    (advanceLinked : siteAt advanceSite.offset = some advanceSite)
    (byteOffset : byteSite.offset = offset) (wordOffset : wordSite.offset = offset + headLength)
    (advanceOffset : advanceSite.offset = offset + headLength + 5)
    (byteInstr : byteSite.instruction = tag.store headLength)
    (wordInstr : wordSite.instruction = outputStoreReg .w 1 source 5)
    (advanceInstr : advanceSite.instruction = ⟨.bin .add .q (.reg .r10) (.imm 3), 4⟩)
    (offsetFit : offset + headLength + 5 < 2 ^ 64)
    (image : ImageLoaded base s.mem) (pc : s.rip = base + BitVec.ofNat 64 offset) (live : s.ms = none)
    (disjoint : ∀ i < 864, ¬ContainsByte s.regs.r10 3 (base + BitVec.ofNat 64 i)) :
    ∃ t trace, Prefix base s t 3 trace ∧ t.rip = base + BitVec.ofNat 64 (offset + headLength + 9) ∧ t.ms = none ∧
      t.regs = s.regs.set .r10 (s.regs.r10 + 3) ∧ t.mem = copyTwoMemory s.mem s.regs.r10 (tag.value s.regs) (s.regs.get source) ∧
      DataTrace (fun _ => False) (ContainsByte s.regs.r10 3) trace ∧
      WrittenSpan trace s.regs.r10 3 := by
  let a := outputStored s .b 0 (tag.value s.regs) headLength
  let b := outputStored a .w 1 (s.regs.get source) 5
  let c := advanceOutput b 3
  have aPC : a.rip = base + BitVec.ofNat 64 wordSite.offset := by
    change s.rip + BitVec.ofNat 64 headLength = _
    rw [wordOffset, pc, BitVec.add_assoc, BitVec.ofNat_add_ofNat]
  have bPC : b.rip = base + BitVec.ofNat 64 advanceSite.offset := by
    change a.rip + BitVec.ofNat 64 5 = _
    rw [advanceOffset, aPC, wordOffset, BitVec.add_assoc, BitVec.ofNat_add_ofNat]
  have cPC : c.rip = base + BitVec.ofNat 64 (offset + headLength + 9) := by
    change b.rip + BitVec.ofNat 64 4 = _
    rw [bPC, advanceOffset, BitVec.add_assoc, BitVec.ofNat_add_ofNat]
  have aImage : ImageLoaded base a.mem := by
    change ImageLoaded base (s.mem.writeSize .b (s.regs.r10 + 0#64) (Value.trunc .b (tag.value s.regs)))
    rw [BitVec.add_zero]
    exact image_after_store image (outputHead_disjoint disjoint)
  have bImage : ImageLoaded base b.mem :=
    image_after_store aImage (outputTail_disjoint disjoint)
  have aStep : step byteSite.instruction s = a := by
    rw [byteInstr]
    exact tag.evaluate s headLength live
  have bStep : step wordSite.instruction a = b := by
    rw [wordInstr]
    exact outputStoreReg_eval a .w 1 source 5 live
  have cStep : step advanceSite.instruction b = c := by
    rw [advanceInstr]
    exact advanceOutput_eval b 3 live
  have p0 := prefix_endpoint (s := s) (m := a) (site := byteSite) byteLinked image
    (by rw [byteOffset]; exact pc) (by rw [byteOffset]; omega)
    live live aStep (by rw [byteInstr]; cases tag <;> intro bad <;> cases bad)
  have p1 := prefix_endpoint (s := a) (m := b) (site := wordSite) wordLinked aImage aPC
    (by rw [wordOffset]; omega) live live bStep (by rw [wordInstr]; intro bad; cases bad)
  have p2 := prefix_endpoint (s := b) (m := c) (site := advanceSite) advanceLinked bImage bPC
    (by rw [advanceOffset]; exact offsetFit) live live cStep (by rw [advanceInstr]; intro bad; cases bad)
  refine ⟨c, _, p0.append (p1.append p2), cPC, live, rfl, ?_, ?_, ?_⟩
  · change (s.mem.writeSize .b (s.regs.r10 + 0#64) (Value.trunc .b (tag.value s.regs))).writeSize .w
      (s.regs.r10 + 1) (Value.trunc .w (s.regs.get source)) = _
    rw [BitVec.add_zero, byteStore_raw, wordStore_raw]
    unfold copyTwoMemory
    rw [BitVec.add_assoc]
    rfl

  · have firstData := tag.observed (s := s) (t := a) byteInstr
    have secondData := outputStoreReg_observed (s := a) (t := b) (size := .w) (offset := 1)
      (source := source) (len := 5) wordInstr
    change DataTrace (fun _ => False) (ContainsByte (s.regs.r10 + BitVec.ofNat 64 1) 2) _ at secondData
    have thirdData : DataTrace (fun _ => False) (ContainsByte s.regs.r10 3) (advanceSite.observation b c) := by
      apply DataTrace.observation
      unfold Site.dataAccesses
      rw [advanceInstr]
      exact DataTrace.empty _ _
    exact (firstData.weaken (fun _ bad => bad) (fun _ touch => touch.widen (by decide))).append
      ((secondData.weaken (fun _ bad => bad) (fun _ touch => touch.shiftInto (by decide))).append thirdData)
  · have firstCoverage := tag.covered (s := s) (t := a) byteInstr
    have secondCoverage := outputStoreReg_covered (s := a) (t := b) (size := .w)
      (offset := 1) (source := source) wordInstr
    change WrittenSpan _ (s.regs.r10 + BitVec.ofNat 64 1) 2 at secondCoverage
    exact firstCoverage.append (secondCoverage.followed (suffix := advanceSite.observation b c))


theorem emit_tag_and_word {s : Cpu} {base : Val} {offset : Nat}
    (tag : TagSource) (headLength : Nat) (source : GPR) (byteSite wordSite advanceSite : Site)
    (byteLinked : siteAt byteSite.offset = some byteSite)
    (wordLinked : siteAt wordSite.offset = some wordSite)
    (advanceLinked : siteAt advanceSite.offset = some advanceSite)
    (byteOffset : byteSite.offset = offset) (wordOffset : wordSite.offset = offset + headLength)
    (advanceOffset : advanceSite.offset = offset + headLength + 5)
    (byteInstr : byteSite.instruction = tag.store headLength)
    (wordInstr : wordSite.instruction = outputStoreReg .w 1 source 5)
    (advanceInstr : advanceSite.instruction = ⟨.bin .add .q (.reg .r10) (.imm 3), 4⟩)
    (offsetFit : offset + headLength + 5 < 2 ^ 64)
    (image : ImageLoaded base s.mem) (pc : s.rip = base + BitVec.ofNat 64 offset) (live : s.ms = none)
    (disjoint : ∀ i < 864, ¬ContainsByte s.regs.r10 3 (base + BitVec.ofNat 64 i)) :
    ∃ t trace, Prefix base s t 3 trace ∧ t.rip = base + BitVec.ofNat 64 (offset + headLength + 9) ∧ t.ms = none ∧
      t.regs = s.regs.set .r10 (s.regs.r10 + 3) ∧ t.mem = copyTwoMemory s.mem s.regs.r10 (tag.value s.regs) (s.regs.get source) := by
  obtain ⟨t, trace, ran, next, done, regs, mem, _, _⟩ := emit_tag_and_word_observed (offset := offset) tag headLength source byteSite wordSite advanceSite byteLinked wordLinked advanceLinked byteOffset wordOffset advanceOffset byteInstr wordInstr advanceInstr offsetFit image pc live disjoint
  exact ⟨t, trace, ran, next, done, regs, mem⟩

end Snappy.CompressBlock.X86_64

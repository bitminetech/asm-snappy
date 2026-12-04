import SnappyProofs.CompressBlock.X86_64CopyChunk

namespace Snappy.CompressBlock.X86_64

open X86

def twoTagMemory (m : Mem) (dest tag value : Val) : Mem :=
  (m.write dest (tag.setWidth 8)).write (dest + 1) (value.setWidth 8)

theorem twoTag_frame (m : Mem) (dest tag value loc : Val) (outside : ¬ContainsByte dest 2 loc) :
    (twoTagMemory m dest tag value).read loc = m.read loc := by
  have d1 : loc ≠ dest + 1 := fun eq => outside ⟨1, by decide, eq⟩
  have d0 : loc ≠ dest := fun eq => outside ⟨0, by decide, by simpa using eq⟩
  simp only [twoTagMemory, Mem.read_write_ne _ _ _ _ d1, Mem.read_write_ne _ _ _ _ d0]

theorem twoTag_bytes (m : Mem) (dest tag value : Val) :
    (twoTagMemory m dest tag value).read dest = tag.setWidth 8 ∧
    (twoTagMemory m dest tag value).read (dest + 1) = value.setWidth 8 := by
  have d : dest ≠ dest + 1 := by bv_omega
  simp only [twoTagMemory, Mem.read_write_ne _ _ _ _ d, Mem.read_write_same, and_self]

theorem image_after_tag_pair {m : Mem} {base dest tag word : Val} (image : ImageLoaded base m)
    (disjoint : ∀ i < 864, ¬ContainsByte dest 2 (base + BitVec.ofNat 64 i)) :
    ImageLoaded base (twoTagMemory m dest tag word) := by
  intro site found
  refine Eq.trans ?_ (image site found)
  unfold Site.bytesAt
  apply List.map_congr_left
  intro i hi
  have within := List.mem_range.mp hi
  have fit := siteBound found
  rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat]
  exact congrArg UInt8.ofBitVec (twoTag_frame _ _ _ _ _ (disjoint _ (by omega)))

private theorem first_disjoint {base dst : Val}
    (disjoint : ∀ i < 864, ¬ ContainsByte dst 2 (base + BitVec.ofNat 64 i)) :
    ∀ i < 864, ¬ ContainsByte dst 1 (base + BitVec.ofNat 64 i) := by
  intro i hi
  rintro ⟨j, hj, eq⟩
  exact disjoint i hi ⟨j, by omega, eq⟩

private theorem second_disjoint {base dst : Val}
    (disjoint : ∀ i < 864, ¬ ContainsByte dst 2 (base + BitVec.ofNat 64 i)) :
    ∀ i < 864, ¬ ContainsByte (dst + 1) 1 (base + BitVec.ofNat 64 i) := by
  intro i hi
  rintro ⟨j, hj, eq⟩
  apply disjoint i hi
  refine ⟨1 + j, by omega, ?_⟩
  change _ = dst + BitVec.ofNat 64 1 + BitVec.ofNat 64 j at eq
  rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat] at eq
  exact eq

theorem emit_tag_pair_observed {s : Cpu} {base : Val} (tag : TagSource) (payload : GPR) (headLen : Nat)
    (head second advance : Site)
    (hasHead : siteAt head.offset = some head) (hasSecond : siteAt second.offset = some second)
    (hasAdvance : siteAt advance.offset = some advance)
    (headDec : head.instruction = tag.store headLen)
    (secondDec : second.instruction = outputStoreReg .b 1 payload 4)
    (advanceDec : advance.instruction = ⟨.bin .add .q (.reg .r10) (.imm 2), 4⟩)
    (secondOffset : second.offset = head.offset + headLen)
    (advanceOffset : advance.offset = second.offset + 4)
    (headFits : head.offset < 2 ^ 64) (secondFits : second.offset < 2 ^ 64)
    (advanceFits : advance.offset < 2 ^ 64)
    (pc : s.rip = base + BitVec.ofNat 64 head.offset) (image : ImageLoaded base s.mem) (live : s.ms = none)
    (disjoint : ∀ i < 864, ¬ContainsByte s.regs.r10 2 (base + BitVec.ofNat 64 i)) :
    ∃ t trace, Prefix base s t 3 trace ∧ t.rip = base + BitVec.ofNat 64 (advance.offset + 4) ∧
      t.mem = twoTagMemory s.mem s.regs.r10 (tag.value s.regs) (s.regs.get payload) ∧
      t.ms = none ∧ t.regs = s.regs.set .r10 (s.regs.r10 + 2) ∧
      DataTrace (fun _ => False) (ContainsByte s.regs.r10 2) trace ∧
      WrittenSpan trace s.regs.r10 2 := by
  let a := outputStored s .b 0 (tag.value s.regs) headLen
  let b := outputStored a .b 1 (s.regs.get payload) 4
  let t := advanceOutput b 2
  have aPC : a.rip = base + BitVec.ofNat 64 second.offset := by
    change s.rip + BitVec.ofNat 64 headLen = _
    rw [pc, BitVec.add_assoc, BitVec.ofNat_add_ofNat, secondOffset]
  have bPC : b.rip = base + BitVec.ofNat 64 advance.offset := by
    change a.rip + BitVec.ofNat 64 4 = _
    rw [aPC, BitVec.add_assoc, BitVec.ofNat_add_ofNat, advanceOffset]
  have tPC : t.rip = base + BitVec.ofNat 64 (advance.offset + 4) := by
    change b.rip + BitVec.ofNat 64 4 = _
    rw [bPC, BitVec.add_assoc, BitVec.ofNat_add_ofNat]
  have aImage : ImageLoaded base a.mem := by
    change ImageLoaded base (s.mem.writeSize .b (s.regs.r10 + 0#64) (Value.trunc .b (tag.value s.regs)))
    rw [BitVec.add_zero]
    exact image_after_store image (first_disjoint disjoint)
  have bImage : ImageLoaded base b.mem := image_after_store aImage (second_disjoint disjoint)
  have p0 := prefix_endpoint (s := s) (m := a) (site := head) hasHead image pc headFits live live
    (by rw [headDec]; exact tag.evaluate s headLen live)
    (by rw [headDec]; cases tag <;> intro bad <;> cases bad)
  have p1 := prefix_endpoint (s := a) (m := b) (site := second) hasSecond aImage aPC secondFits live live
    (by rw [secondDec]; exact outputStoreReg_eval a .b 1 payload 4 live) (by rw [secondDec]; intro bad; cases bad)
  have p2 := prefix_endpoint (s := b) (m := t) (site := advance) hasAdvance bImage bPC advanceFits live live
    (by rw [advanceDec]; exact advanceOutput_eval b 2 live) (by rw [advanceDec]; intro bad; cases bad)
  refine ⟨t, _, p0.append (p1.append p2), tPC, ?_, live, rfl, ?_, ?_⟩
  · change (s.mem.writeSize .b (s.regs.r10 + 0#64) (Value.trunc .b (tag.value s.regs))).writeSize .b
      (s.regs.r10 + 1) (Value.trunc .b (s.regs.get payload)) = _
    rw [BitVec.add_zero, byteStore_raw, byteStore_raw]
    rfl

  · have firstData := tag.observed (s := s) (t := a) headDec
    have secondData := outputStoreReg_observed (s := a) (t := b) (size := .b) (offset := 1)
      (source := payload) (len := 4) secondDec
    change DataTrace (fun _ => False) (ContainsByte (s.regs.r10 + BitVec.ofNat 64 1) 1) _ at secondData
    have thirdData : DataTrace (fun _ => False) (ContainsByte s.regs.r10 2) (advance.observation b t) := by
      apply DataTrace.observation
      unfold Site.dataAccesses
      rw [advanceDec]
      exact DataTrace.empty _ _
    exact (firstData.weaken (fun _ bad => bad) (fun _ touch => touch.widen (by decide))).append
      ((secondData.weaken (fun _ bad => bad) (fun _ touch => touch.shiftInto (by decide))).append thirdData)
  · have firstCoverage := tag.covered (s := s) (t := a) headDec
    have secondCoverage := outputStoreReg_covered (s := a) (t := b) (size := .b)
      (offset := 1) (source := payload) secondDec
    change WrittenSpan _ (s.regs.r10 + BitVec.ofNat 64 1) 1 at secondCoverage
    exact firstCoverage.append (secondCoverage.followed (suffix := advance.observation b t))


theorem emit_tag_pair {s : Cpu} {base : Val} (tag : TagSource) (payload : GPR) (headLen : Nat)
    (head second advance : Site)
    (hasHead : siteAt head.offset = some head) (hasSecond : siteAt second.offset = some second)
    (hasAdvance : siteAt advance.offset = some advance)
    (headDec : head.instruction = tag.store headLen)
    (secondDec : second.instruction = outputStoreReg .b 1 payload 4)
    (advanceDec : advance.instruction = ⟨.bin .add .q (.reg .r10) (.imm 2), 4⟩)
    (secondOffset : second.offset = head.offset + headLen)
    (advanceOffset : advance.offset = second.offset + 4)
    (headFits : head.offset < 2 ^ 64) (secondFits : second.offset < 2 ^ 64)
    (advanceFits : advance.offset < 2 ^ 64)
    (pc : s.rip = base + BitVec.ofNat 64 head.offset) (image : ImageLoaded base s.mem) (live : s.ms = none)
    (disjoint : ∀ i < 864, ¬ContainsByte s.regs.r10 2 (base + BitVec.ofNat 64 i)) :
    ∃ t trace, Prefix base s t 3 trace ∧ t.rip = base + BitVec.ofNat 64 (advance.offset + 4) ∧
      t.mem = twoTagMemory s.mem s.regs.r10 (tag.value s.regs) (s.regs.get payload) ∧
      t.ms = none ∧ t.regs = s.regs.set .r10 (s.regs.r10 + 2) := by
  obtain ⟨t, trace, ran, next, mem, done, regs, _, _⟩ := emit_tag_pair_observed tag payload headLen head second advance hasHead hasSecond hasAdvance headDec secondDec advanceDec secondOffset advanceOffset headFits secondFits advanceFits pc image live disjoint
  exact ⟨t, trace, ran, next, mem, done, regs⟩

end Snappy.CompressBlock.X86_64

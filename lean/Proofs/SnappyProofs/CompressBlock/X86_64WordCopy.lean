import SnappyProofs.CompressBlock.X86_64WriteCoverage
import SnappyProofs.CompressBlock.X86_64WordTest

namespace Snappy.CompressBlock.X86_64

open X86

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem word_copy_one {base : Val} {offset : Nat} {s : Cpu}
    (linked : WordLinked offset) (inside : offset + 26 ≤ 864)
    (load : ImageLoaded base s.mem) (pc : s.rip = base + BitVec.ofNat 64 (offset + 6)) (live : s.ms = none)
    (canonical : X86.canonical (base + BitVec.ofNat 64 offset) = true)
    (writeSafe : ∀ off < 864, ¬ContainsByte s.regs.r10 8 (base + BitVec.ofNat 64 off)) :
    ∃ t trace, Prefix base s t 6 trace ∧ ImageLoaded base t.mem ∧ t.ms = none ∧
      t.rip = base + BitVec.ofNat 64 offset ∧
      t.mem = s.mem.writeSize .q s.regs.r10 (s.mem.readSize .q s.regs.rdx) ∧
      t.regs.rax = s.regs.rax - 8 ∧ t.regs.rdx = s.regs.rdx + 8 ∧ t.regs.r10 = s.regs.r10 + 8 ∧
      payloadSaved t.regs = payloadSaved s.regs ∧
      DataTrace (ContainsByte s.regs.rdx 8) (ContainsByte s.regs.r10 8) trace ∧
      WrittenSpan trace s.regs.r10 8 := by
  let site0 : Site := ⟨offset + 6, [0x4c, 0x8b, 0x1a], loadCopyWord⟩
  let site1 : Site := ⟨offset + 9, [0x4d, 0x89, 0x1a], storeCopyWord⟩
  let site2 : Site := ⟨offset + 12, [0x48, 0x83, 0xc2, 8], advanceSourceWord⟩
  let site3 : Site := ⟨offset + 16, [0x49, 0x83, 0xc2, 8], advanceDestWord⟩
  let site4 : Site := ⟨offset + 20, [0x48, 0x83, 0xe8, 8], decrementWords⟩
  let site5 : Site := ⟨offset + 24, [0xeb, 0xe6], repeatWords⟩
  let a := loadWord s .r11 .rdx 0 3
  let b := storeWord a
  let c := advanceWord b .rdx
  let d := advanceWord c .r10
  let e := reduceWords d
  let final := tableAt e (base + BitVec.ofNat 64 offset)
  have i0 : siteAt site0.offset = some site0 := linked _ (by simp [site0, wordSites])
  have i1 : siteAt site1.offset = some site1 := linked _ (by simp [site1, wordSites])
  have i2 : siteAt site2.offset = some site2 := linked _ (by simp [site2, wordSites])
  have i3 : siteAt site3.offset = some site3 := linked _ (by simp [site3, wordSites])
  have i4 : siteAt site4.offset = some site4 := linked _ (by simp [site4, wordSites])
  have i5 : siteAt site5.offset = some site5 := linked _ (by simp [site5, wordSites])
  have written : b.mem = s.mem.writeSize .q s.regs.r10 (s.mem.readSize .q s.regs.rdx) := by
    change s.mem.writeSize .q s.regs.r10 (s.mem.readSize .q (s.regs.rdx + 0#64)) = _
    rw [BitVec.add_zero]
  have safe : ImageLoaded base b.mem := by rw [written]; exact image_after_word_of_extent load writeSafe
  have aPC : a.rip = base + BitVec.ofNat 64 (offset + 9) := addPC (n := 3) pc
  have bPC : b.rip = base + BitVec.ofNat 64 (offset + 12) := addPC (n := 3) aPC
  have cPC : c.rip = base + BitVec.ofNat 64 (offset + 16) := addPC (n := 4) bPC
  have dPC : d.rip = base + BitVec.ofNat 64 (offset + 20) := addPC (n := 4) cPC
  have ePC : e.rip = base + BitVec.ofNat 64 (offset + 24) := addPC (n := 4) dPC
  have back : e.rip + 2#64 - 26#64 = base + BitVec.ofNat 64 offset := by
    rw [ePC]
    rw [BitVec.ofNat_add]
    change base + (BitVec.ofNat 64 offset + 24#64) + 2#64 - 26#64 = _
    bv_omega
  have last : step repeatWords e = final := by rw [repeatWords_eval e live (by rwa [back]), back]
  have p0 := prefix_endpoint (s := s) (m := a) (site := site0) i0 load pc
    (by change offset + 6 < 2 ^ 64; omega) live live (load_eval s .r11 .rdx 0 3 live) (by intro impossible; cases impossible)
  have p1 := prefix_endpoint (s := a) (m := b) (site := site1) i1 load aPC
    (by change offset + 9 < 2 ^ 64; omega) live live (storeWord_eval a live) (by intro impossible; cases impossible)
  have p2 := prefix_endpoint (s := b) (m := c) (site := site2) i2 safe bPC
    (by change offset + 12 < 2 ^ 64; omega) live live (advanceWord_eval b .rdx live) (by intro impossible; cases impossible)
  have p3 := prefix_endpoint (s := c) (m := d) (site := site3) i3 safe cPC
    (by change offset + 16 < 2 ^ 64; omega) live live (advanceWord_eval c .r10 live) (by intro impossible; cases impossible)
  have p4 := prefix_endpoint (s := d) (m := e) (site := site4) i4 safe dPC
    (by change offset + 20 < 2 ^ 64; omega) live live (reduceWords_eval d live) (by intro impossible; cases impossible)
  have p5 := prefix_endpoint (s := e) (m := final) (site := site5) i5 safe ePC
    (by change offset + 24 < 2 ^ 64; omega) live live last (by intro impossible; cases impossible)
  refine ⟨final, _, p0.append (p1.append (p2.append (p3.append (p4.append p5)))), safe, live, rfl, written, rfl, rfl, rfl, rfl, ?_, ?_⟩
  · apply DataTrace.append
    · apply DataTrace.observation
      apply DataTrace.single
      intro i hi
      simp only [Ea.addr, Ea.offset, Regs.get, Bool.false_eq_true, ↓reduceIte]
      change ContainsByte s.regs.rdx 8 (s.regs.rdx + 0#64 + 0#64 + BitVec.ofNat 64 i)
      rw [BitVec.add_zero, BitVec.add_zero]
      exact ⟨i, hi, rfl⟩
    apply DataTrace.append
    · apply DataTrace.observation
      apply DataTrace.single
      intro i hi
      simp only [Ea.addr, Ea.offset, Regs.get, Bool.false_eq_true, ↓reduceIte]
      change ContainsByte s.regs.r10 8 (s.regs.r10 + 0#64 + 0#64 + BitVec.ofNat 64 i)
      rw [BitVec.add_zero, BitVec.add_zero]
      exact ⟨i, hi, rfl⟩
    apply DataTrace.append
    · exact DataTrace.observation (DataTrace.empty _ _)
    apply DataTrace.append
    · exact DataTrace.observation (DataTrace.empty _ _)
    apply DataTrace.append
    · exact DataTrace.observation (DataTrace.empty _ _)
    exact DataTrace.observation (DataTrace.empty _ _)
  · have store : site1.instruction.op = .mov .q (.mem {base := some .r10}) (.reg .r11) := rfl
    have coverage := write_observed (s := a) (t := b) store
    simp only [Ea.addr, Ea.offset, Regs.get, Bool.false_eq_true, ↓reduceIte] at coverage
    change WrittenSpan _ (s.regs.r10 + 0#64 + 0#64) 8 at coverage
    rw [BitVec.add_zero, BitVec.add_zero] at coverage
    exact coverage.followed.prepend


def copyWords (memory : Mem) (src dst : Val) : Nat → Mem
  | 0 => memory
  | words + 1 => copyWords (memory.writeSize .q dst (memory.readSize .q src)) (src + 8) (dst + 8) words

/-- The qword loop copies the full words of the payload and reaches
the byte tail with its remaining count and the two advanced cursors. -/
theorem copy_all_words {base : Val} {offset : Nat} (words : Nat) {s : Cpu}
    (linked : WordLinked offset) (inside : offset + 26 ≤ 864)
    (load : ImageLoaded base s.mem) (pc : s.rip = base + BitVec.ofNat 64 offset) (live : s.ms = none)
    (loop : X86.canonical (base + BitVec.ofNat 64 offset) = true)
    (endBranch : X86.canonical (base + BitVec.ofNat 64 (offset + 26)) = true)
    (inputLength : s.regs.rax.toNat / 8 = words)
    (writeSafe : ∀ i < 8 * words, ∀ off < 864, base + BitVec.ofNat 64 off ≠ s.regs.r10 + BitVec.ofNat 64 i) :
    ∃ t trace, Prefix base s t (8 * words + 2) trace ∧ t.ms = none ∧ ImageLoaded base t.mem ∧
      t.rip = base + BitVec.ofNat 64 (offset + 26) ∧ t.regs.rax.toNat = s.regs.rax.toNat % 8 ∧
      t.mem = copyWords s.mem s.regs.rdx s.regs.r10 words ∧
      t.regs.rdx = s.regs.rdx + BitVec.ofNat 64 (8 * words) ∧
      t.regs.r10 = s.regs.r10 + BitVec.ofNat 64 (8 * words) ∧
      payloadSaved t.regs = payloadSaved s.regs ∧
      DataTrace (ContainsByte s.regs.rdx (8 * words)) (ContainsByte s.regs.r10 (8 * words)) trace ∧
      WrittenSpan trace s.regs.r10 (8 * words) := by
  induction words generalizing s with
  | zero =>
    obtain ⟨final, events, first, mem, regs, remain, after, data⟩ := word_test linked inside load pc live endBranch
    have less : s.regs.rax.toNat < 8 := by omega
    rw [ite_eq_left less] at after
    refine ⟨final, events, first, remain, ?_, after, ?_, mem, ?_, ?_, congrArg payloadSaved regs, data.weaken (fun _ bad => bad.elim) (fun _ bad => bad.elim), WrittenSpan.zero _ _⟩
    · rwa [mem]
    · rw [regs, Nat.mod_eq_of_lt less]
    · simp [regs]
    · simp [regs]
  | succ remaining ih =>
    obtain ⟨tested, first, testedRun, testedMem, testedRegs, testedLive, after, testData⟩ :=
      word_test linked inside load pc live endBranch
    have wordAvailable : 8 ≤ s.regs.rax.toNat := by omega
    rw [ite_eq_right (Nat.not_lt_of_ge wordAvailable)] at after
    have firstWrite : ∀ off < 864, ¬ContainsByte tested.regs.r10 8 (base + BitVec.ofNat 64 off) := by
      rw [testedRegs]
      rintro off permitted ⟨i, hi, equal⟩
      exact writeSafe i (by omega) off permitted equal
    have image : ImageLoaded base tested.mem := by rwa [testedMem]
    obtain ⟨one, nextEvents, nextRun, codeKept, nextLive, nextPC, nextMem, items, src, dst, saved, nextData, firstWriteSpan⟩ :=
      word_copy_one linked inside image after testedLive loop firstWrite
    have count : one.regs.rax.toNat = s.regs.rax.toNat - 8 := by
      rw [items, testedRegs, BitVec.toNat_sub_of_le]
      · rfl
      · exact wordAvailable
    have nextLength : one.regs.rax.toNat / 8 = remaining := by omega
    have furtherSafe : ∀ i < 8 * remaining, ∀ off < 864, base + BitVec.ofNat 64 off ≠
        one.regs.r10 + BitVec.ofNat 64 i := by
      intro i hi off valid
      rw [dst, testedRegs, BitVec.add_assoc]
      change _ ≠ s.regs.r10 + (BitVec.ofNat 64 8 + BitVec.ofNat 64 i)
      rw [BitVec.ofNat_add_ofNat]
      exact writeSafe (8 + i) (by omega) off valid
    obtain ⟨final, rest, continued, finalLive, finalImage, finish, left, written, source, output, finalSaved, laterData, restWriteSpan⟩ :=
      ih codeKept nextPC nextLive nextLength furtherSafe
    have cost : 2 + 6 + (8 * remaining + 2) = 8 * (remaining + 1) + 2 := by omega
    refine ⟨final, _, cost ▸ (testedRun.append nextRun).append continued, finalLive, finalImage,
      finish, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [left, count]
      omega
    · rw [written, nextMem, src, dst, testedMem, testedRegs]
      rfl
    · rw [source, src, testedRegs, BitVec.add_assoc]
      change _ + (BitVec.ofNat 64 8 + BitVec.ofNat 64 (8 * remaining)) = _
      rw [BitVec.ofNat_add_ofNat, show 8 + 8 * remaining = 8 * (remaining + 1) by omega]
    · rw [output, dst, testedRegs, BitVec.add_assoc]
      change _ + (BitVec.ofNat 64 8 + BitVec.ofNat 64 (8 * remaining)) = _
      rw [BitVec.ofNat_add_ofNat, show 8 + 8 * remaining = 8 * (remaining + 1) by omega]
    · exact finalSaved.trans (saved.trans (congrArg payloadSaved testedRegs))
    · have initialData : DataTrace (ContainsByte s.regs.rdx (8 * (remaining + 1)))
          (ContainsByte s.regs.r10 (8 * (remaining + 1))) first :=
        testData.weaken (fun _ bad => bad.elim) (fun _ bad => bad.elim)
      rw [testedRegs] at nextData
      have firstData : DataTrace (ContainsByte s.regs.rdx (8 * (remaining + 1)))
          (ContainsByte s.regs.r10 (8 * (remaining + 1))) nextEvents :=
        nextData.weaken (fun _ touch => touch.widen (by omega)) (fun _ touch => touch.widen (by omega))
      rw [src, dst, testedRegs] at laterData
      have lastData : DataTrace (ContainsByte s.regs.rdx (8 * (remaining + 1)))
          (ContainsByte s.regs.r10 (8 * (remaining + 1))) rest :=
        laterData.weaken (fun _ touch => touch.shiftInto (start := 8) (by omega))
          (fun _ touch => touch.shiftInto (start := 8) (by omega))
      exact (initialData.append firstData).append lastData
    · rw [testedRegs] at firstWriteSpan
      rw [dst, testedRegs] at restWriteSpan
      have cover := (firstWriteSpan.prepend (before := first)).append restWriteSpan
      change WrittenSpan _ _ (8 + 8 * remaining) at cover
      rwa [show 8 + 8 * remaining = 8 * (remaining + 1) by omega] at cover

end Snappy.CompressBlock.X86_64

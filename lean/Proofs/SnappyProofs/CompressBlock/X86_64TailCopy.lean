import SnappyProofs.CompressBlock.X86_64WriteCoverage
import SnappyProofs.CompressBlock.X86_64TailTest

namespace Snappy.CompressBlock.X86_64

open X86

private theorem image_after_byte {m : Mem} {base destination : Val} {byte : BitVec 8}
    (loaded : ImageLoaded base m)
    (separated : ∀ off < 864, base + BitVec.ofNat 64 off ≠ destination) :
    ImageLoaded base (m.write destination byte) := by
  intro site member
  refine Eq.trans ?_ (loaded site member)
  unfold Site.bytesAt
  apply List.map_congr_left
  intro i atByte
  have inside := List.mem_range.mp atByte
  have boundary := siteBound member
  congr 1
  rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat]
  exact Mem.read_write_ne _ _ _ _ (separated (site.offset + i) (by omega))

private theorem addPC {base x : Val} {i n : Nat}
    (pc : x = base + BitVec.ofNat 64 i) :
    x + BitVec.ofNat 64 n = base + BitVec.ofNat 64 (i + n) := by
  rw [pc, BitVec.add_assoc, BitVec.ofNat_add_ofNat]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem tail_copy_one {base : Val} {offset : Nat} {s : Cpu}
    (linked : TailLinked offset) (inside : offset + 23 ≤ 864)
    (load : ImageLoaded base s.mem) (pc : s.rip = base + BitVec.ofNat 64 (offset + 5)) (live : s.ms = none)
    (canonical : X86.canonical (base + BitVec.ofNat 64 offset) = true)
    (writeSafe : ∀ off < 864, base + BitVec.ofNat 64 off ≠ s.regs.r10) :
    ∃ t trace, Prefix base s t 6 trace ∧ ImageLoaded base t.mem ∧ t.ms = none ∧
      t.rip = base + BitVec.ofNat 64 offset ∧
      t.mem = s.mem.write s.regs.r10 (s.mem.read s.regs.rdx) ∧
      t.regs.rax = s.regs.rax - 1 ∧ t.regs.rdx = s.regs.rdx + 1 ∧ t.regs.r10 = s.regs.r10 + 1 ∧
      payloadSaved t.regs = payloadSaved s.regs ∧
      DataTrace (ContainsByte s.regs.rdx 1) (ContainsByte s.regs.r10 1) trace ∧
      WrittenSpan trace s.regs.r10 1 := by
  let site0 : Site := ⟨offset + 5, [0x44, 0x0f, 0xb6, 0x1a], loadTail⟩
  let site1 : Site := ⟨offset + 9, [0x45, 0x88, 0x1a], storeTail⟩
  let site2 : Site := ⟨offset + 12, [0x48, 0xff, 0xc2], nextSourceTail⟩
  let site3 : Site := ⟨offset + 15, [0x49, 0xff, 0xc2], nextDestTail⟩
  let site4 : Site := ⟨offset + 18, [0x48, 0xff, 0xc8], advanceTail⟩
  let site5 : Site := ⟨offset + 21, [0xeb, 0xe9], repeatTail⟩
  let a := loadTailState s
  let b := storeTailState a
  let c := incrementRegister b .rdx
  let d := incrementRegister c .r10
  let e := decrementTailState d
  let final := tableAt e (base + BitVec.ofNat 64 offset)
  have i0 : siteAt site0.offset = some site0 := linked _ (by simp [site0, tailSites])
  have i1 : siteAt site1.offset = some site1 := linked _ (by simp [site1, tailSites])
  have i2 : siteAt site2.offset = some site2 := linked _ (by simp [site2, tailSites])
  have i3 : siteAt site3.offset = some site3 := linked _ (by simp [site3, tailSites])
  have i4 : siteAt site4.offset = some site4 := linked _ (by simp [site4, tailSites])
  have i5 : siteAt site5.offset = some site5 := linked _ (by simp [site5, tailSites])
  have written : b.mem = s.mem.write s.regs.r10 (s.mem.read s.regs.rdx) := by
    change s.mem.write s.regs.r10 (((s.mem.read s.regs.rdx).zeroExtend 64).setWidth 8) = _
    have h : ((s.mem.read s.regs.rdx).zeroExtend 64).setWidth 8 = s.mem.read s.regs.rdx := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth_of_le (by decide : 8 ≤ 64),
        Nat.mod_eq_of_lt (s.mem.read s.regs.rdx).isLt]
    rw [h]
  have safe : ImageLoaded base b.mem := by rw [written]; exact image_after_byte load writeSafe
  have aPC : a.rip = base + BitVec.ofNat 64 (offset + 9) := addPC (n := 4) pc
  have bPC : b.rip = base + BitVec.ofNat 64 (offset + 12) := addPC (n := 3) aPC
  have cPC : c.rip = base + BitVec.ofNat 64 (offset + 15) := addPC (n := 3) bPC
  have dPC : d.rip = base + BitVec.ofNat 64 (offset + 18) := addPC (n := 3) cPC
  have ePC : e.rip = base + BitVec.ofNat 64 (offset + 21) := addPC (n := 3) dPC
  have back : e.rip + 2#64 - 23#64 = base + BitVec.ofNat 64 offset := by
    rw [ePC]
    rw [BitVec.ofNat_add]
    change base + (BitVec.ofNat 64 offset + 21#64) + 2#64 - 23#64 = _
    bv_omega
  have last : step repeatTail e = final := by rw [repeatTail_eval e live (by rwa [back]), back]
  have p0 := prefix_endpoint (s := s) (m := a) (site := site0) i0 load pc
    (by change offset + 5 < 2 ^ 64; omega) live live (loadTail_eval s live) (by intro impossible; cases impossible)
  have p1 := prefix_endpoint (s := a) (m := b) (site := site1) i1 load aPC
    (by change offset + 9 < 2 ^ 64; omega) live live (storeTail_eval a live) (by intro impossible; cases impossible)
  have p2 := prefix_endpoint (s := b) (m := c) (site := site2) i2 safe bPC
    (by change offset + 12 < 2 ^ 64; omega) live live (incRegister_eval b .rdx live) (by intro impossible; cases impossible)
  have p3 := prefix_endpoint (s := c) (m := d) (site := site3) i3 safe cPC
    (by change offset + 15 < 2 ^ 64; omega) live live (incRegister_eval c .r10 live) (by intro impossible; cases impossible)
  have p4 := prefix_endpoint (s := d) (m := e) (site := site4) i4 safe dPC
    (by change offset + 18 < 2 ^ 64; omega) live live (decrementTail_eval d live) (by intro impossible; cases impossible)
  have p5 := prefix_endpoint (s := e) (m := final) (site := site5) i5 safe ePC
    (by change offset + 21 < 2 ^ 64; omega) live live last (by intro impossible; cases impossible)
  refine ⟨final, _, p0.append (p1.append (p2.append (p3.append (p4.append p5)))), safe, live, rfl, written, rfl, rfl, rfl, rfl, ?_, ?_⟩
  · apply DataTrace.append
    · apply DataTrace.observation
      apply DataTrace.single
      intro i hi
      simp only [Ea.addr, Ea.offset, Regs.get, Bool.false_eq_true, ↓reduceIte]
      change ContainsByte s.regs.rdx 1 (s.regs.rdx + 0#64 + 0#64 + BitVec.ofNat 64 i)
      rw [BitVec.add_zero, BitVec.add_zero]
      exact ⟨i, hi, rfl⟩
    apply DataTrace.append
    · apply DataTrace.observation
      apply DataTrace.single
      intro i hi
      simp only [Ea.addr, Ea.offset, Regs.get, Bool.false_eq_true, ↓reduceIte]
      change ContainsByte s.regs.r10 1 (s.regs.r10 + 0#64 + 0#64 + BitVec.ofNat 64 i)
      rw [BitVec.add_zero, BitVec.add_zero]
      exact ⟨i, hi, rfl⟩
    apply DataTrace.append
    · exact DataTrace.observation (DataTrace.empty _ _)
    apply DataTrace.append
    · exact DataTrace.observation (DataTrace.empty _ _)
    apply DataTrace.append
    · exact DataTrace.observation (DataTrace.empty _ _)
    exact DataTrace.observation (DataTrace.empty _ _)
  · have store : site1.instruction.op = .mov .b (.mem {base := some .r10}) (.reg .r11) := rfl
    have coverage := write_observed (s := a) (t := b) store
    simp only [Ea.addr, Ea.offset, Regs.get, Bool.false_eq_true, ↓reduceIte] at coverage
    change WrittenSpan _ (s.regs.r10 + 0#64 + 0#64) 1 at coverage
    rw [BitVec.add_zero, BitVec.add_zero] at coverage
    exact coverage.followed.prepend


def copyTailBytes (memory : Mem) (src dst : Val) : Nat → Mem
  | 0 => memory
  | length + 1 => copyTailBytes (memory.write dst (memory.read src)) (src + 1) (dst + 1) length

/-- The byte-copy loop retires eight instructions for each copy
and two instructions for its terminating empty-count test. -/
theorem copy_tail {base : Val} {offset : Nat} (length : Nat) {s : Cpu}
    (linked : TailLinked offset) (inside : offset + 23 ≤ 864)
    (load : ImageLoaded base s.mem) (pc : s.rip = base + BitVec.ofNat 64 offset) (live : s.ms = none)
    (loop : X86.canonical (base + BitVec.ofNat 64 offset) = true)
    (endBranch : X86.canonical (base + BitVec.ofNat 64 (offset + 23)) = true)
    (inputLength : s.regs.rax.toNat = length)
    (writeSafe : ∀ i < length, ∀ off < 864, base + BitVec.ofNat 64 off ≠ s.regs.r10 + BitVec.ofNat 64 i) :
    ∃ t trace, Prefix base s t (8 * length + 2) trace ∧ t.ms = none ∧ ImageLoaded base t.mem ∧
      t.rip = base + BitVec.ofNat 64 (offset + 23) ∧ t.regs.rax = 0 ∧
      t.mem = copyTailBytes s.mem s.regs.rdx s.regs.r10 length ∧
      t.regs.rdx = s.regs.rdx + BitVec.ofNat 64 length ∧ t.regs.r10 = s.regs.r10 + BitVec.ofNat 64 length ∧
      payloadSaved t.regs = payloadSaved s.regs ∧
      DataTrace (ContainsByte s.regs.rdx (length)) (ContainsByte s.regs.r10 (length)) trace ∧
      WrittenSpan trace s.regs.r10 (length) := by
  induction length generalizing s with
  | zero =>
    obtain ⟨final, events, first, mem, regs, remain, after, data⟩ := tail_test linked inside load pc live endBranch
    have empty : s.regs.rax = 0 := BitVec.eq_of_toNat_eq inputLength
    rw [ite_eq_left empty] at after
    refine ⟨final, events, first, remain, ?_, after, ?_, mem, ?_, ?_, congrArg payloadSaved regs, data.weaken (fun _ bad => bad.elim) (fun _ bad => bad.elim), WrittenSpan.zero _ _⟩
    · rwa [mem]
    · rwa [regs]
    · simp [regs]
    · simp [regs]
  | succ remaining ih =>
    obtain ⟨tested, first, testedRun, testedMem, testedRegs, testedLive, after, testData⟩ :=
      tail_test linked inside load pc live endBranch
    have nonzero : s.regs.rax ≠ 0 := by
      intro zero
      rw [zero] at inputLength
      cases inputLength
    rw [ite_eq_right nonzero] at after
    have firstWrite : ∀ off < 864, base + BitVec.ofNat 64 off ≠ tested.regs.r10 := by
      rw [testedRegs]
      intro off permitted
      simpa using writeSafe 0 (by omega) off permitted
    have image : ImageLoaded base tested.mem := by rwa [testedMem]
    obtain ⟨one, nextEvents, nextRun, codeKept, nextLive, nextPC, nextMem, items, src, dst, saved, nextData, firstWriteSpan⟩ :=
      tail_copy_one linked inside image after testedLive loop firstWrite
    have nextLength : one.regs.rax.toNat = remaining := by
      rw [items, testedRegs, BitVec.toNat_sub_of_le]
      · change s.regs.rax.toNat - 1 = remaining
        omega
      · change 1 ≤ s.regs.rax.toNat
        omega
    have furtherSafe : ∀ i < remaining, ∀ off < 864, base + BitVec.ofNat 64 off ≠
        one.regs.r10 + BitVec.ofNat 64 i := by
      intro i hi off valid
      rw [dst, testedRegs, BitVec.add_assoc]
      change _ ≠ s.regs.r10 + (BitVec.ofNat 64 1 + BitVec.ofNat 64 i)
      rw [BitVec.ofNat_add_ofNat]
      exact writeSafe (1 + i) (by omega) off valid
    obtain ⟨final, rest, continued, finalLive, finalImage, finish, noMore, written, source, output, finalSaved, laterData, restWriteSpan⟩ :=
      ih codeKept nextPC nextLive nextLength furtherSafe
    have cost : 2 + 6 + (8 * remaining + 2) = 8 * (remaining + 1) + 2 := by omega
    refine ⟨final, _, cost ▸ (testedRun.append nextRun).append continued, finalLive, finalImage,
      finish, noMore, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [written, nextMem, src, dst, testedMem, testedRegs]
      rfl
    · rw [source, src, testedRegs, BitVec.add_assoc]
      change _ + (BitVec.ofNat 64 1 + BitVec.ofNat 64 remaining) = _
      rw [BitVec.ofNat_add_ofNat, Nat.add_comm 1 remaining]
    · rw [output, dst, testedRegs, BitVec.add_assoc]
      change _ + (BitVec.ofNat 64 1 + BitVec.ofNat 64 remaining) = _
      rw [BitVec.ofNat_add_ofNat, Nat.add_comm 1 remaining]
    · exact finalSaved.trans (saved.trans (congrArg payloadSaved testedRegs))
    · have initialData : DataTrace (ContainsByte s.regs.rdx (remaining + 1))
          (ContainsByte s.regs.r10 (remaining + 1)) first :=
        testData.weaken (fun _ bad => bad.elim) (fun _ bad => bad.elim)
      rw [testedRegs] at nextData
      have firstData : DataTrace (ContainsByte s.regs.rdx (remaining + 1))
          (ContainsByte s.regs.r10 (remaining + 1)) nextEvents :=
        nextData.weaken (fun _ touch => touch.widen (by omega)) (fun _ touch => touch.widen (by omega))
      rw [src, dst, testedRegs] at laterData
      have lastData : DataTrace (ContainsByte s.regs.rdx (remaining + 1))
          (ContainsByte s.regs.r10 (remaining + 1)) rest :=
        laterData.weaken (fun _ touch => touch.shiftInto (start := 1) (by omega))
          (fun _ touch => touch.shiftInto (start := 1) (by omega))
      exact (initialData.append firstData).append lastData
    · rw [testedRegs] at firstWriteSpan
      rw [dst, testedRegs] at restWriteSpan
      have cover := (firstWriteSpan.prepend (before := first)).append restWriteSpan
      change WrittenSpan _ _ (1 + remaining) at cover
      rwa [show 1 + remaining = remaining + 1 by omega] at cover

end Snappy.CompressBlock.X86_64

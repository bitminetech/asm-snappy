import SnappyProofs.CompressBlock.X86_64CompareWidth

namespace Snappy.CompressBlock.X86_64

open X86

def sourceByte (s : Cpu) (index : Val) : BitVec 8 :=
  s.mem.read (s.regs.r8 + index)

private theorem sourceWord_byte (s : Cpu) (index : GPR) :
    sourceWord s .b index = (sourceByte s (s.regs.get index)).zeroExtend 64 := by
  simp [sourceWord, sourceByte, Mem.readSize, Mem.readN, Size.bytes]

private theorem byteInDword (a : BitVec 8) :
    Value.trunc .b (Value.trunc .d (Value.zext .b (a.zeroExtend 64))) = a.zeroExtend 64 := by
  apply BitVec.eq_of_toNat_eq
  simp only [Value.zext, truncateNat, Size.bits, BitVec.toNat_setWidth_of_le (by decide : 8 ≤ 64)]
  rw [Nat.mod_eq_of_lt a.isLt, Nat.mod_eq_of_lt (show a.toNat < 2 ^ 32 by have h := a.isLt; omega),
    Nat.mod_eq_of_lt a.isLt]

private theorem byteNormalized (a : BitVec 8) : Value.trunc .b (a.zeroExtend 64) = a.zeroExtend 64 := by
  apply BitVec.eq_of_toNat_eq
  simp only [truncateNat, Size.bits, BitVec.toNat_setWidth_of_le (by decide : 8 ≤ 64)]
  exact Nat.mod_eq_of_lt a.isLt

private theorem byteCompare {s : Cpu} :
    let loaded := sourceLoaded s (Value.zext .b (sourceWord s .b .rdx)) 5
    (sourceCompared loaded .b .r14).flags.zf = decide (sourceByte s s.regs.rdx = sourceByte s s.regs.r14) := by
  dsimp only
  rw [sourceCompared_zf]
  have left : Value.trunc .b (sourceLoaded s (Value.zext .b (sourceWord s .b .rdx)) 5).regs.rax =
      (sourceByte s s.regs.rdx).zeroExtend 64 := by
    simp only [sourceLoaded, Regs.set, Value.writeView, sourceWord_byte, Regs.get]
    exact byteInDword _
  have right : Value.trunc .b (sourceWord (sourceLoaded s (Value.zext .b (sourceWord s .b .rdx)) 5) .b .r14) =
      (sourceByte s s.regs.r14).zeroExtend 64 := by
    rw [sourceWord_byte]
    change Value.trunc .b ((sourceByte s s.regs.r14).zeroExtend 64) = _
    exact byteNormalized _
  rw [left, right]
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  constructor
  · intro same
    apply BitVec.eq_of_toNat_eq
    have low := congrArg BitVec.toNat same
    simpa only [BitVec.toNat_setWidth_of_le (by decide : 8 ≤ 64)] using low
  · intro same
    rw [same]

/-- The actual byte equality test reads both bytes and branches to the
copy emitter on the first mismatch. -/
theorem compare_match_bytes {s : Cpu} {base : Val} (image : ImageLoaded base s.mem)
    (pc : s.rip = base + 327#64) (live : s.ms = none)
    (canonicalExit : canonical (base + 346#64) = true) :
    ∃ t events, Prefix base s t 3 events ∧ t.ms = none ∧ t.mem = s.mem ∧
      t.regs = (sourceLoaded s (Value.zext .b (sourceWord s .b .rdx)) 5).regs ∧
      t.rip = (base + if sourceByte s s.regs.rdx = sourceByte s s.regs.r14 then 338#64 else 346#64) ∧
      DataTrace (fun addr => ContainsByte (s.regs.r8 + s.regs.rdx) 1 addr ∨
        ContainsByte (s.regs.r8 + s.regs.r14) 1 addr) (fun _ => False) events := by
  let loadSite : Site := ⟨327, [0x41, 0x0f, 0xb6, 0x04, 0x10], loadSourceByte .rdx⟩
  let compareSite : Site := ⟨332, [0x43, 0x3a, 0x04, 0x30], compareSource .b .r14⟩
  let branchSite : Site := ⟨336, [0x75, 8], ⟨.jcc .ne 8, 2⟩⟩
  let a := sourceLoaded s (Value.zext .b (sourceWord s .b .rdx)) 5
  let b := sourceCompared a .b .r14
  let t := tableAt b (base + if sourceByte s s.regs.rdx = sourceByte s s.regs.r14 then 338#64 else 346#64)
  have i0 : siteAt loadSite.offset = some loadSite := by decide +kernel
  have i1 : siteAt compareSite.offset = some compareSite := by decide +kernel
  have i2 : siteAt branchSite.offset = some branchSite := by decide +kernel
  have aPC : a.rip = base + 332#64 := by
    change s.rip + 5#64 = _
    rw [pc, BitVec.add_assoc]
    rfl
  have bPC : b.rip = base + 336#64 := by
    change a.rip + 4#64 = _
    rw [aPC, BitVec.add_assoc]
    rfl
  have canon : canonical (b.rip + 2#64 + 8#64) = true := by
    rw [bPC, BitVec.add_assoc, BitVec.add_assoc]
    exact canonicalExit
  have branch : step branchSite.instruction b = t := by
    change step ⟨.jcc .ne 8, 2⟩ b = _
    rw [mismatch_eval b 8 live canon]
    change tableAt b (if b.flags.zf then b.rip + 2#64 else b.rip + 2#64 + 8#64) = _
    rw [show b.flags.zf = decide (sourceByte s s.regs.rdx = sourceByte s s.regs.r14) from byteCompare, bPC]
    by_cases equal : sourceByte s s.regs.rdx = sourceByte s s.regs.r14 <;>
      simp [t, equal, BitVec.add_assoc]
  have p0 := prefix_endpoint (s := s) (m := a) (site := loadSite) i0 image pc
    (by decide) live live (loadSourceByte_eval s .rdx live) (by intro bad; cases bad)
  have p1 := prefix_endpoint (s := a) (m := b) (site := compareSite) i1 image aPC
    (by decide) live live (compareSource_eval a .b .r14 live) (by intro bad; cases bad)
  have p2 := prefix_endpoint (s := b) (m := t) (site := branchSite) i2 image bPC
    (by decide) live live branch (by intro bad; cases bad)
  refine ⟨t, _, p0.append (p1.append p2), live, rfl, rfl, rfl, ?_⟩
  have first := loadSourceByte_observed (site := loadSite) (s := s) (t := a) .rdx rfl
  have second := compareSource_observed (site := compareSite) (s := a) (t := b) .b .r14 rfl
  change DataTrace (ContainsByte (s.regs.r8 + s.regs.r14) 1) (fun _ => False) _ at second
  exact (first.weaken (fun _ touch => .inl touch) (fun _ bad => bad)).append
    ((second.weaken (fun _ touch => .inr touch) (fun _ bad => bad)).append
      (DataTrace.observation (DataTrace.empty _ _)))

end Snappy.CompressBlock.X86_64

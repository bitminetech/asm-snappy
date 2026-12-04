import SnappyProofs.CompressBlock.X86_64ProbeWords
import SnappyProofs.CompressBlock.X86_64SearchInit

namespace Snappy.CompressBlock.X86_64

open X86

private theorem hash_to_index (id : BitVec 32) : Value.trunc .d (id.zeroExtend 64) = id.zeroExtend 64 := by
  apply BitVec.eq_of_toNat_eq
  simp only [truncateNat, Size.bits, BitVec.toNat_setWidth_of_le (by decide : 32 ≤ 64)]
  exact Nat.mod_eq_of_lt id.isLt

/-- The next probe's four-byte source word is hashed and saved in R15. -/
theorem next_probe_hash_observed {s : Cpu} {base : Val} (image : ImageLoaded base s.mem)
    (pc : s.rip = base + 165#64) (live : s.ms = none) (shift : s.regs.rcx.toNat < 32) :
    let index := hashWord (BitVec.ofNat 32 (sourceWord s .d .rbp).toNat) s.regs.rcx.toNat
    ∃ t trace, Prefix base s t 4 trace ∧ t.rip = base + 180#64 ∧ t.ms = none ∧ t.mem = s.mem ∧
      t.regs = (s.regs.set .rax (index.zeroExtend 64)).set .r15 (index.zeroExtend 64) ∧
      DataTrace (ContainsByte (s.regs.r8 + s.regs.rbp) 4) (fun _ => False) trace := by
  let loadSite : Site := ⟨165, [0x41, 0x8b, 0x04, 0x28], loadSourceWord .rbp⟩
  let multiplySite : Site := ⟨169, [0x69, 0xc0, 0xbd, 0xa7, 0x35, 0x1e], multiplyInstr⟩
  let shiftSite : Site := ⟨175, [0xd3, 0xe8], shiftInstr⟩
  let saveSite : Site := ⟨177, [0x41, 0x89, 0xc7], ⟨.mov .d (.reg .r15) (.reg .rax), 3⟩⟩
  let a := sourceLoaded s (sourceWord s .d .rbp) 4
  have i0 : siteAt loadSite.offset = some loadSite := by decide +kernel
  have i1 : siteAt multiplySite.offset = some multiplySite := by decide +kernel
  have i2 : siteAt shiftSite.offset = some shiftSite := by decide +kernel
  have i3 : siteAt saveSite.offset = some saveSite := by decide +kernel
  have aPC : a.rip = base + 169#64 := by change s.rip + 4#64 = _; rw [pc, BitVec.add_assoc]; rfl
  have aShift : a.regs.rcx.toNat < 32 := shift
  have aRegs : a.regs = s.regs.set .rax (sourceWord s .d .rbp) := by
    change s.regs.set .rax (Value.trunc .d (sourceWord s .d .rbp)) = _
    rw [sourceWord_dword]
  have p0 := prefix_endpoint (s := s) (m := a) (site := loadSite) i0 image pc (by decide) live live
    (loadSourceWord_eval s .rbp live) (by intro bad; cases bad)
  obtain ⟨b, _, hashed, bLive, bMem, bPC, bRegs, hashData⟩ := hash_pair_observed multiplySite shiftSite i1 i2
    rfl rfl rfl (by decide) (by decide) aPC image live aShift
  let t := seedHash b
  have bAt : b.rip = base + 177#64 := bPC
  have tPC : t.rip = base + 180#64 := by change b.rip + 3#64 = _; rw [bAt, BitVec.add_assoc]; rfl
  have bImage : ImageLoaded base b.mem := by rw [bMem]; exact image
  have p3 := prefix_endpoint (s := b) (m := t) (site := saveSite) i3 bImage bAt (by decide) bLive bLive
    (seedHash_eval b bLive) (by intro bad; cases bad)
  refine ⟨t, _, p0.append (hashed.append p3), tPC, bLive, bMem, ?_, ?_⟩
  · change b.regs.set .r15 (Value.trunc .d b.regs.rax) = _
    rw [bRegs, hashRegisterOutput, aRegs]
    simp only [Regs.set, hash_to_index]
  · have loaded := loadSourceWord_observed (site := loadSite) (s := s) (t := a) .rbp rfl
    exact loaded.append ((hashData.weaken (fun _ bad => bad.elim) (fun _ bad => bad)).append
      (DataTrace.observation (DataTrace.empty _ _)))

theorem next_probe_hash {s : Cpu} {base : Val} (image : ImageLoaded base s.mem)
    (pc : s.rip = base + 165#64) (live : s.ms = none) (shift : s.regs.rcx.toNat < 32) :
    let index := hashWord (BitVec.ofNat 32 (sourceWord s .d .rbp).toNat) s.regs.rcx.toNat
    ∃ t trace, Prefix base s t 4 trace ∧ t.rip = base + 180#64 ∧ t.ms = none ∧ t.mem = s.mem ∧
      t.regs = (s.regs.set .rax (index.zeroExtend 64)).set .r15 (index.zeroExtend 64) := by
  obtain ⟨t, trace, path, atEnd, alive, memory, regs, _⟩ := next_probe_hash_observed image pc live shift
  exact ⟨t, trace, path, atEnd, alive, memory, regs⟩

end Snappy.CompressBlock.X86_64

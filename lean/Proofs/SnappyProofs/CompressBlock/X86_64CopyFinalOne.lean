import SnappyProofs.CompressBlock.X86_64CopyFinalOneBits
import SnappyProofs.CompressBlock.X86_64TagPair

namespace Snappy.CompressBlock.X86_64

open X86

set_option maxRecDepth 32768 in
private theorem store_copy_one {s : Cpu} {base : Val} (image : ImageLoaded base s.mem)
    (pc : s.rip = base + 444#64) (live : s.ms = none) (target : canonical (base + 480#64) = true)
    (disjoint : ∀ i < 864, ¬ContainsByte s.regs.r10 2 (base + BitVec.ofNat 64 i)) :
    ∃ t trace, Prefix base s t 4 trace ∧ t.rip = base + 480#64 ∧ t.ms = none ∧
      t.regs = s.regs.set .r10 (s.regs.r10 + 2) ∧ t.mem = twoTagMemory s.mem s.regs.r10 s.regs.rdx s.regs.r11 ∧ DataTrace (fun _ => False) (ContainsByte s.regs.r10 2) trace ∧
      WrittenSpan trace s.regs.r10 2 := by
  let head : Site := ⟨444, [0x41, 0x88, 0x12], outputStoreReg .b 0 .rdx 3⟩
  let dist : Site := ⟨447, [0x45, 0x88, 0x5a, 1], outputStoreReg .b 1 .r11 4⟩
  let bump : Site := ⟨451, [0x49, 0x83, 0xc2, 2], ⟨.bin .add .q (.reg .r10) (.imm 2), 4⟩⟩
  let jump : Site := ⟨455, [0xeb, 0x17], ⟨.jmp (.rel 23), 2⟩⟩
  obtain ⟨a, trace, written, aPC, aMem, aLive, aRegs, wroteData, covered⟩ := emit_tag_pair_observed (.register .rdx) .r11 3
    head dist bump (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl rfl rfl rfl rfl
    (by decide) (by decide) (by decide) pc image live disjoint
  let t := tableAt a (base + 480#64)
  have aImage : ImageLoaded base a.mem := by
    rw [aMem]
    exact image_after_tag_pair image disjoint
  have aDest : a.rip + BitVec.ofNat 64 2 + (23 : Val) = base + 480#64 := by
    rw [aPC, BitVec.add_assoc, BitVec.add_assoc]
    rfl
  have aTarget : canonical (a.rip + BitVec.ofNat 64 2 + (23 : Val)) = true := by
    rw [aDest]
    exact target
  have eval : step jump.instruction a = t := by
    change step ⟨.jmp (.rel 23), 2⟩ a = _
    rw [directJump_eval a 23 2 aLive aTarget, aDest]
  have linked : siteAt jump.offset = some jump := by decide +kernel
  have last := prefix_endpoint (s := a) (m := t) (site := jump) linked aImage aPC
    (by decide) aLive aLive eval (by intro bad; cases bad)
  exact ⟨t, trace ++ jump.observation a t, written.append last, rfl, aLive, aRegs, aMem, wroteData.append (DataTrace.observation (DataTrace.empty _ _)), covered.followed⟩

/-- The two-byte form encodes both the short length and high distance
bits in the type-1 tag, then writes the low distance byte. -/
theorem emit_final_copy_one {s : Cpu} {base : Val} (image : ImageLoaded base s.mem)
    (pc : s.rip = base + 418#64) (live : s.ms = none) (target : canonical (base + 480#64) = true)
    (disjoint : ∀ i < 864, ¬ContainsByte s.regs.r10 2 (base + BitVec.ofNat 64 i)) :
    ∃ t trace, Prefix base s t 11 trace ∧ t.rip = base + 480#64 ∧ t.ms = none ∧
      t.regs = ((s.regs.set .rax (copyOneLengthBits s.regs.rax)).set .rdx
        (copyOneTagVal s.regs.r11 s.regs.rax)).set .r10 (s.regs.r10 + 2) ∧
      t.mem = twoTagMemory s.mem s.regs.r10 (copyOneTagVal s.regs.r11 s.regs.rax) s.regs.r11 ∧ DataTrace (fun _ => False) (ContainsByte s.regs.r10 2) trace ∧
      WrittenSpan trace s.regs.r10 2 := by
  obtain ⟨a, first, distance, aPC, aLive, aMem, aRegs, distanceData⟩ := prepare_copy_one_distance image pc live
  have aImage : ImageLoaded base a.mem := by rwa [aMem]
  obtain ⟨b, second, pack, bPC, bLive, bMem, bRegs, packData⟩ := pack_copy_one_tag aImage aPC aLive
  have bImage : ImageLoaded base b.mem := by rw [bMem]; exact aImage
  have bRegs' : b.regs = (s.regs.set .rax (copyOneLengthBits s.regs.rax)).set .rdx
      (copyOneTagVal s.regs.r11 s.regs.rax) := by
    rw [bRegs, aRegs]
    rfl
  have bDisjoint : ∀ i < 864, ¬ContainsByte b.regs.r10 2 (base + BitVec.ofNat 64 i) := by
    rw [bRegs']
    exact disjoint
  obtain ⟨t, third, store, tPC, tLive, tRegs, tMem, storedData, coverage⟩ := store_copy_one bImage bPC bLive target bDisjoint
  rw [bRegs', bMem, aMem] at tMem
  rw [bRegs'] at tRegs storedData coverage
  exact ⟨t, first ++ (second ++ third), distance.append (pack.append store), tPC, tLive, tRegs, tMem,
    (distanceData.weaken (fun _ bad => bad) (fun _ bad => bad.elim)).append
      ((packData.weaken (fun _ bad => bad) (fun _ bad => bad.elim)).append storedData), coverage.prepend.prepend⟩

end Snappy.CompressBlock.X86_64

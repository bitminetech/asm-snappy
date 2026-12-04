import SnappyProofs.UncompressBlock.X86_64Position

namespace Snappy.UncompressBlock.X86_64

open X86

private def getTag : Instr := ⟨.mov .d (.reg .rcx) (.reg .rax), 2⟩
private def tagKind : Instr := ⟨.bin .and .d (.reg .rcx) (.imm 3), 3⟩
private def cmpTag : Instr := ⟨.bin .cmp .d (.reg .rcx) (.imm 1), 3⟩
private def wideJump : Instr := ⟨.jcc .ne 36, 2⟩

private theorem copyHeaderSites :
    AtEncoding 189 getTag ∧ AtEncoding 191 tagKind ∧ AtEncoding 194 cmpTag ∧ AtEncoding 197 wideJump := by
  decide +kernel

private theorem nat_of_tag (tag : BitVec 8) : (tag.zeroExtend 64).toNat = tag.toNat := by
  simp only [BitVec.zeroExtend, BitVec.toNat_setWidth]
  exact Nat.mod_eq_of_lt (by have := tag.isLt; omega)

private theorem tag_dword (tag : BitVec 8) : Value.trunc .d (tag.zeroExtend 64) = tag.zeroExtend 64 := by
  apply trunc_small
  rw [nat_of_tag]
  have := tag.isLt
  simp only [Size.bits]
  omega

private theorem low_two (tag : BitVec 8) :
    tag.zeroExtend 64 &&& 3#64 = BitVec.ofNat 64 (tag.toNat % 4) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_and, nat_of_tag, BitVec.toNat_ofNat]
  change tag.toNat &&& 3 = tag.toNat % 4 % 2 ^ 64
  rw [Nat.mod_eq_of_lt (by omega), show tag.toNat &&& 3 = tag.toNat % 4 from
    Nat.and_two_pow_sub_one_eq_mod _ 2]

set_option linter.unusedSimpArgs false in
private theorem copy_tag (state : Cpu) (tag : BitVec 8) (live : state.ms = none)
    (value : state.regs.rax = tag.zeroExtend 64) :
    step getTag state =
      { state with regs := state.regs.set .rcx (tag.zeroExtend 64)
                   rip := state.rip + 2 } := by
  simp [getTag, step, Cpu.stopped, live, Op.lockIllegal, Operand.isMem, wellFormed2,
    Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setRip, Regs.get,
    Value.writeView, value, tag_dword]

set_option linter.unusedSimpArgs false in
private theorem kind_tag (state : Cpu) (tag : BitVec 8) (live : state.ms = none)
    (value : state.regs.rcx = tag.zeroExtend 64) :
    let next := step tagKind state
    next.regs = state.regs.set .rcx (BitVec.ofNat 64 (tag.toNat % 4)) ∧
      next.rip = state.rip + 3 ∧ next.mem = state.mem ∧ next.ms = none := by
  have fits : Value.trunc .d (BitVec.ofNat 64 (tag.toNat % 4)) = BitVec.ofNat 64 (tag.toNat % 4) := by
    apply trunc_small
    simp only [Size.bits, BitVec.toNat_ofNat]
    omega
  simp [tagKind, step, Cpu.stopped, live, Op.lockIllegal, Operand.isMem, wellFormed2,
    Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setRip, Regs.get,
    Cpu.undefBit, Cpu.setFlags, Value.writeView, value, tag_dword, low_two, fits,
    show Value.trunc .d 3#64 = 3#64 from rfl]

set_option linter.unusedSimpArgs false in
private theorem compare_kind (state : Cpu) (kind : Nat) (less : kind < 4) (live : state.ms = none)
    (value : state.regs.rcx = BitVec.ofNat 64 kind) :
    let next := step cmpTag state
    next.flags.zf = decide (kind = 1) ∧ next.rip = state.rip + 3 ∧
      next.regs = state.regs ∧ next.mem = state.mem ∧ next.ms = none := by
  have cases : kind = 0 ∨ kind = 1 ∨ kind = 2 ∨ kind = 3 := by omega
  rcases cases with rfl | rfl | rfl | rfl <;>
    simp [cmpTag, step, Cpu.stopped, live, Op.lockIllegal, Operand.isMem, wellFormed2,
      Cpu.readOperand, Cpu.getReg, Cpu.setRip, Regs.get, Cpu.setFlags, value,
      Flags.sub, Flags.fromResult, Flags.subResult, Value.isZero, Value.trunc] <;> decide

theorem replay_copy_dispatch {initial : CallState} {current : Cpu} {tag : BitVec 8}
    (entry : CallEntry initial) (image : ImageLoaded initial.cpu.rip current.mem)
    (running : current.ms = none) (atCopy : current.rip = initial.cpu.rip + 189#64)
    (value : current.regs.rax = tag.zeroExtend 64) :
    ∃ final trace, trace.length = 4 ∧ Traced initial.cpu.rip trace current final ∧ ReadFree trace ∧
      final.rip = initial.cpu.rip + (if tag.toNat % 4 = 1 then 199#64 else 235#64) ∧
      final.regs = current.regs.set .rcx (BitVec.ofNat 64 (tag.toNat % 4)) ∧
      final.mem = current.mem ∧ final.ms = none := by
  let moved := step getTag current
  have moveEffect := copy_tag current tag running value
  change moved = _ at moveEffect
  have movePC : moved.rip = initial.cpu.rip + 191#64 := by
    rw [moveEffect]
    change current.rip + 2#64 = _
    rw [atCopy, BitVec.add_assoc]
    rfl
  have moveMem : moved.mem = current.mem := by rw [moveEffect]
  have moveLive : moved.ms = none := by rw [moveEffect]; exact running
  have moveValue : moved.regs.rcx = tag.zeroExtend 64 := by rw [moveEffect]; rfl
  let masked := step tagKind moved
  have mask := kind_tag moved tag moveLive moveValue
  change masked.regs = _ ∧ masked.rip = _ ∧ masked.mem = _ ∧ masked.ms = _ at mask
  have maskPC : masked.rip = initial.cpu.rip + 194#64 := by
    rw [mask.2.1, movePC, BitVec.add_assoc]
    rfl
  have maskMem : masked.mem = current.mem := mask.2.2.1.trans moveMem
  have maskValue : masked.regs.rcx = BitVec.ofNat 64 (tag.toNat % 4) := by rw [mask.1]; rfl
  let compared := step cmpTag masked
  have cmp := compare_kind masked (tag.toNat % 4) (Nat.mod_lt _ (by decide)) mask.2.2.2 maskValue
  change compared.flags.zf = _ ∧ compared.rip = _ ∧ compared.regs = _ ∧ compared.mem = _ ∧
    compared.ms = _ at cmp
  have cmpPC : compared.rip = initial.cpu.rip + 197#64 := by
    rw [cmp.2.1, maskPC, BitVec.add_assoc]
    rfl
  have cmpMem : compared.mem = current.mem := cmp.2.2.2.1.trans maskMem
  have target : canonical (compared.rip + 2#64 + 36#64) = true := by
    rw [cmpPC, BitVec.add_assoc, BitVec.add_assoc]
    exact code_address entry (show 235 < 385 by decide)
  let final := step wideJump compared
  have effect := branch compared .ne 36 2 cmp.2.2.2.2 target
  change final = _ at effect
  have finalLive : final.ms = none := by rw [effect]; exact cmp.2.2.2.2
  have finalPC : final.rip = initial.cpu.rip + (if tag.toNat % 4 = 1 then 199#64 else 235#64) := by
    rw [effect]
    by_cases byte : tag.toNat % 4 = 1 <;> simp [Cc.eval, cmp.1, cmpPC, byte, BitVec.add_assoc]
  obtain ⟨a, an, first, aFree⟩ := replay_readfree copyHeaderSites.1 image atCopy running moveLive
  obtain ⟨b, bn, second, bFree⟩ := replay_readfree copyHeaderSites.2.1 (moveMem.symm ▸ image) movePC moveLive mask.2.2.2
  obtain ⟨c, cn, third, cFree⟩ := replay_readfree copyHeaderSites.2.2.1 (maskMem.symm ▸ image) maskPC
    mask.2.2.2 cmp.2.2.2.2
  obtain ⟨d, dn, fourth, dFree⟩ := replay_readfree copyHeaderSites.2.2.2 (cmpMem.symm ▸ image) cmpPC
    cmp.2.2.2.2 finalLive
  exact ⟨final, a ++ b ++ c ++ d, by simp [an, bn, cn, dn], ((first.append second).append third).append fourth,
    ((aFree.append bFree).append cFree).append dFree, finalPC, by rw [effect, cmp.2.2.1, mask.1, moveEffect]; rfl, by rw [effect]; exact cmpMem, finalLive⟩


end Snappy.UncompressBlock.X86_64

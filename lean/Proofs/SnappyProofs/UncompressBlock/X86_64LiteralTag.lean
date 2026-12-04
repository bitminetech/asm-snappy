import SnappyProofs.UncompressBlock.X86_64Segment

namespace Snappy.UncompressBlock.X86_64

open X86

private def shiftTag : Instr := ⟨.shift .shr .d (.reg .rax) (.imm8 2), 3⟩
private def compareLength : Instr := ⟨.bin .cmp .d (.reg .rax) (.imm 60), 3⟩
private def longBranch : Instr := ⟨.jcc .ae 6, 2⟩
private def shortLength : Instr := ⟨.lea .q .rdi {base := some .rax, disp := 1}, 4⟩
private def doneBranch : Instr := ⟨.jmp (.rel 46), 2⟩
private def fieldWidth : Instr := ⟨.lea .q .rsi {base := some .rax, disp := -59}, 4⟩

private theorem literalSites :
    AtEncoding 46 shiftTag ∧ AtEncoding 49 compareLength ∧ AtEncoding 52 longBranch ∧
      AtEncoding 54 shortLength ∧ AtEncoding 58 doneBranch ∧ AtEncoding 60 fieldWidth := by
  decide +kernel

private theorem smallTag (tag : BitVec 8) :
    (tag.zeroExtend 64).toNat = tag.toNat := by
  simp only [BitVec.zeroExtend, BitVec.toNat_setWidth]
  exact Nat.mod_eq_of_lt (by have := tag.isLt; omega)

private theorem shiftedTag (tag : BitVec 8) :
    tag.zeroExtend 64 >>> 2 = BitVec.ofNat 64 (tag.toNat / 4) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ushiftRight, smallTag, BitVec.toNat_ofNat]
  rw [Nat.shiftRight_eq_div_pow]
  change tag.toNat / 4 = tag.toNat / 4 % 2 ^ 64
  exact (Nat.mod_eq_of_lt (by have := tag.isLt; omega)).symm

set_option linter.unusedSimpArgs false in
private theorem shift_view (state : Cpu) (tag : BitVec 8) (running : state.ms = none)
    (tagged : state.regs.rax = tag.zeroExtend 64) :
    let next := step shiftTag state
    next.rip = state.rip + 3 ∧ next.regs = state.regs.set .rax (BitVec.ofNat 64 (tag.toNat / 4)) ∧
      next.mem = state.mem ∧ next.ms = none := by
  have fits : Value.trunc .d (tag.zeroExtend 64) = tag.zeroExtend 64 := by
    apply trunc_small
    rw [smallTag]
    have := tag.isLt
    simp only [Size.bits]
    omega
  have shrFits : Value.trunc .d (BitVec.ofNat 64 (tag.toNat / 4)) = BitVec.ofNat 64 (tag.toNat / 4) := by
    apply trunc_small
    simp only [BitVec.toNat_ofNat, Size.bits]
    have := tag.isLt
    omega
  simp [shiftTag, step, Cpu.stopped, running, Op.lockIllegal, Operand.isMem, Cpu.readOperand,
    Cpu.getReg, Regs.get, Cpu.setRip, Cpu.setFlags, Cpu.setReg, Cpu.writeOperand, Cpu.undefBit,
    Value.writeView, Flags.shiftCount, tagged, fits, shrFits, shiftedTag]

set_option linter.unusedSimpArgs false in
private theorem compare_view (state : Cpu) (length : Nat) (less : length < 64) (running : state.ms = none)
    (value : state.regs.rax = BitVec.ofNat 64 length) :
    let next := step compareLength state
    next.rip = state.rip + 3 ∧ next.flags.cf = decide (length < 60) ∧
      next.regs = state.regs ∧ next.mem = state.mem ∧ next.ms = none := by
  have fits : Value.trunc .d (BitVec.ofNat 64 length) = BitVec.ofNat 64 length := by
    apply trunc_small
    simp only [BitVec.toNat_ofNat, Size.bits]
    omega
  simp [compareLength, step, Cpu.stopped, running, Op.lockIllegal, Operand.isMem, wellFormed2, Cpu.readOperand,
    Cpu.getReg, Regs.get, Cpu.setRip, Cpu.setFlags, Flags.sub, Flags.subCF, Value.uval, value, fits,
    show Value.trunc .d 60#64 = 60#64 from rfl, Nat.mod_eq_of_lt (by omega : length < 2 ^ 64)]

/-- The literal dispatch selects the short tag count or the extended
little-endian field width using the value loaded from the source. -/
theorem replay_literal_dispatch {initial : CallState} {current : Cpu} {tag : BitVec 8}
    (entry : CallEntry initial) (loaded : ImageLoaded initial.cpu.rip current.mem)
    (running : current.ms = none) (atLiteral : current.rip = initial.cpu.rip + 46)
    (value : current.regs.rax = tag.zeroExtend 64) :
    ∃ final trace, trace.length = 3 ∧ Traced initial.cpu.rip trace current final ∧ ReadFree trace ∧
      final.rip = initial.cpu.rip + (if tag.toNat / 4 < 60 then 54#64 else 60#64) ∧
      final.regs = current.regs.set .rax (BitVec.ofNat 64 (tag.toNat / 4)) ∧
      final.mem = current.mem ∧ final.ms = none := by
  let shifted := step shiftTag current
  have shr := shift_view current tag running value
  change shifted.rip = _ ∧ shifted.regs = _ ∧ shifted.mem = _ ∧ shifted.ms = _ at shr
  have shiftPC : shifted.rip = initial.cpu.rip + 49#64 := by
    rw [shr.1, atLiteral, BitVec.add_assoc]
    rfl
  have shiftValue : shifted.regs.rax = BitVec.ofNat 64 (tag.toNat / 4) := by
    rw [shr.2.1]
    rfl
  let compared := step compareLength shifted
  have cmp := compare_view shifted (tag.toNat / 4) (by have := tag.isLt; omega) shr.2.2.2 shiftValue
  change compared.rip = _ ∧ compared.flags.cf = _ ∧ compared.regs = _ ∧ compared.mem = _ ∧ compared.ms = _ at cmp
  have cmpPC : compared.rip = initial.cpu.rip + 52#64 := by
    rw [cmp.1, shiftPC, BitVec.add_assoc]
    rfl
  have target : canonical (compared.rip + 2#64 + 6#64) = true := by
    rw [cmpPC, BitVec.add_assoc, BitVec.add_assoc]
    exact code_address entry (show 60 < 385 by decide)
  let final := step longBranch compared
  have finalEffect := branch compared .ae 6 2 cmp.2.2.2.2 target
  change final = _ at finalEffect
  have finalPC : final.rip = initial.cpu.rip + (if tag.toNat / 4 < 60 then 54#64 else 60#64) := by
    rw [finalEffect]
    by_cases short : tag.toNat / 4 < 60 <;> simp [Cc.eval, cmp.2.1, cmpPC, short, BitVec.add_assoc]
  have finalLive : final.ms = none := by rw [finalEffect]; exact cmp.2.2.2.2
  obtain ⟨a, aLen, first, aFree⟩ := replay_readfree literalSites.1 loaded atLiteral running shr.2.2.2
  obtain ⟨b, bLen, second, bFree⟩ := replay_readfree literalSites.2.1 (shr.2.2.1.symm ▸ loaded)
    shiftPC shr.2.2.2 cmp.2.2.2.2
  obtain ⟨c, cLen, third, cFree⟩ := replay_readfree literalSites.2.2.1 ((cmp.2.2.2.1.trans shr.2.2.1).symm ▸ loaded)
    cmpPC cmp.2.2.2.2 finalLive
  exact ⟨final, a ++ b ++ c, by simp [aLen, bLen, cLen], (first.append second).append third, (aFree.append bFree).append cFree, finalPC,
    by rw [finalEffect]; exact cmp.2.2.1.trans shr.2.1,
    by rw [finalEffect]; exact cmp.2.2.2.1.trans shr.2.2.1, finalLive⟩


set_option linter.unusedSimpArgs false in
private theorem lea_q (state : Cpu) (dst src : GPR) (displacement : Val) (length : Nat)
    (running : state.ms = none) :
    step ⟨.lea .q dst {base := some src, disp := displacement}, length⟩ state =
      { state with regs := state.regs.set dst (state.regs.get src + displacement)
                   rip := state.rip + BitVec.ofNat 64 length } := by
  simp [step, Cpu.stopped, running, Op.lockIllegal, Cpu.setRip, Cpu.setReg, Ea.offset, Scale.toVal,
    Value.writeView, Value.trunc_q]

set_option linter.unusedSimpArgs false in
private theorem jump (state : Cpu) (displacement : Val) (length : Nat) (running : state.ms = none)
    (valid : canonical (state.rip + BitVec.ofNat 64 length + displacement) = true) :
    step ⟨.jmp (.rel displacement), length⟩ state =
      { state with rip := state.rip + BitVec.ofNat 64 length + displacement } := by
  simp [step, Cpu.stopped, running, Op.lockIllegal, Cpu.setRipChecked, valid, Cpu.setRip]

theorem replay_short_length {initial : CallState} {current : Cpu} {count : Nat}
    (entry : CallEntry initial) (loaded : ImageLoaded initial.cpu.rip current.mem)
    (running : current.ms = none) (atShort : current.rip = initial.cpu.rip + 54)
    (value : current.regs.rax = BitVec.ofNat 64 count) :
    ∃ final trace, trace.length = 2 ∧ Traced initial.cpu.rip trace current final ∧ ReadFree trace ∧
      final = { current with regs := current.regs.set .rdi (BitVec.ofNat 64 (count + 1))
                             rip := initial.cpu.rip + 106 } := by
  let encoded := step shortLength current
  have encodedEffect : encoded = { current with regs := current.regs.set .rdi (BitVec.ofNat 64 (count + 1))
                                                rip := initial.cpu.rip + 58 } := by
    change step ⟨.lea .q .rdi {base := some .rax, disp := 1}, 4⟩ current = _
    rw [lea_q _ _ _ _ _ running]
    simp only [Regs.get, value, atShort, BitVec.add_assoc, BitVec.ofNat_add]
    rfl
  have encodedPC : encoded.rip = initial.cpu.rip + 58 := by rw [encodedEffect]
  have encodedLive : encoded.ms = none := by rw [encodedEffect]; exact running
  have encodedMem : encoded.mem = current.mem := by rw [encodedEffect]
  have valid : canonical (encoded.rip + 2#64 + 46#64) = true := by
    rw [encodedPC, BitVec.add_assoc, BitVec.add_assoc]
    exact code_address entry (show 106 < 385 by decide)
  let final := step doneBranch encoded
  have effect := jump encoded 46 2 encodedLive valid
  change final = _ at effect
  have finalLive : final.ms = none := by rw [effect]; exact encodedLive
  obtain ⟨first, firstLen, readLEN, firstFree⟩ := replay_readfree literalSites.2.2.2.1 loaded atShort running encodedLive
  obtain ⟨second, secondLen, goNext, secondFree⟩ := replay_readfree literalSites.2.2.2.2.1
    (encodedMem.symm ▸ loaded) encodedPC encodedLive finalLive
  refine ⟨final, first ++ second, by simp [firstLen, secondLen], readLEN.append goNext, firstFree.append secondFree, ?_⟩
  rw [effect, encodedEffect]
  simp only [BitVec.add_assoc]
  rfl

theorem replay_long_width {initial : CallState} {current : Cpu} {count : Nat}
    (loaded : ImageLoaded initial.cpu.rip current.mem) (running : current.ms = none)
    (atLong : current.rip = initial.cpu.rip + 60) (value : current.regs.rax = BitVec.ofNat 64 count)
    (length : 60 ≤ count) :
    ∃ final trace, trace.length = 1 ∧ Traced initial.cpu.rip trace current final ∧ ReadFree trace ∧
      final = { current with regs := current.regs.set .rsi (BitVec.ofNat 64 (count - 59))
                             rip := initial.cpu.rip + 64 } := by
  let final := step fieldWidth current
  have effect : final = { current with regs := current.regs.set .rsi (BitVec.ofNat 64 (count - 59))
                                       rip := initial.cpu.rip + 64 } := by
    change step ⟨.lea .q .rsi {base := some .rax, disp := -59}, 4⟩ current = _
    rw [lea_q _ _ _ _ _ running]
    have countEq : count = (count - 59) + 59 := by omega
    simp only [Regs.get, value, atLong, BitVec.add_assoc]
    have width : BitVec.ofNat 64 count + (-59 : Val) = BitVec.ofNat 64 (count - 59) := by
      rw [← show BitVec.ofNat 64 ((count - 59) + 59) = BitVec.ofNat 64 count from congrArg _ countEq.symm,
        BitVec.ofNat_add, BitVec.add_assoc]
      simp
    rw [width]
    rfl
  have finalLive : final.ms = none := by rw [effect]; exact running
  obtain ⟨trace, size, ran, free⟩ := replay_readfree literalSites.2.2.2.2.2 loaded atLong running finalLive
  exact ⟨final, trace, size, ran, free, effect⟩


end Snappy.UncompressBlock.X86_64

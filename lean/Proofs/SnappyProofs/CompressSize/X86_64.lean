import X86.Semantics

namespace Snappy.CompressSize.X86_64

open X86

private theorem trunc64 (v : Val) : Value.trunc .q v = v := by
  change v &&& BitVec.allOnes 64 = v
  exact BitVec.and_allOnes

/-- The unsigned division model accepts a zero high dividend word and divisor 6. -/
theorem division_does_not_fault (count : Val) :
    Value.divPairU .q 0#64 count 6#64 =
      some (count / 6, BitVec.ofNat 64 (count.toNat % 6)) := by
  have wide := count.isLt
  have bounded : ¬2 ^ 64 ≤ count.toNat / 6 := by omega
  simp [Value.divPairU, Value.dividendU, Value.uval, Size.bits, bounded]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_udiv, BitVec.toNat_ofNat]
  change (count.toNat / 6) % 2 ^ 64 = count.toNat / 6
  exact Nat.mod_eq_of_lt (by omega)

/-- The original x86 instruction retires and sets RAX to the quotient. The
statement quantifies over the undefined-flags oracle of the pinned model. -/
theorem division_instruction (s : Cpu) (live : s.ms = none)
    (high : s.getReg .q .rdx = 0) (divisor : s.getReg .q .rcx = 6) :
    let out := step ⟨.muldiv .div .q (.reg .rcx), 3⟩ s
    out.ms = none ∧ out.getReg .q .rax = s.getReg .q .rax / 6 ∧
      out.rip = s.rip + 3 ∧ out.mem = s.mem := by
  have highRaw : s.regs.rdx = 0 := by simpa [Cpu.getReg, Regs.get, trunc64] using high
  have divisorRaw : s.regs.rcx = 6 := by simpa [Cpu.getReg, Regs.get, trunc64] using divisor
  simp [step, Cpu.stopped, live, Cpu.mdHi, Cpu.readOperand, highRaw, divisorRaw,
    division_does_not_fault, Cpu.undefBit, Cpu.setRip, Cpu.setFlags, Cpu.setMdPair, Cpu.setReg,
    Cpu.getReg, Regs.get, Regs.set, Value.writeView]

end Snappy.CompressSize.X86_64

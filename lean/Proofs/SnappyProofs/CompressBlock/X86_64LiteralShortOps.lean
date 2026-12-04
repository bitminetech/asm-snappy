import SnappyProofs.CompressBlock.X86_64TagStores
import SnappyProofs.CompressBlock.X86_64TailOps
import SnappyProofs.CompressBlock.X86_64RegisterOps
import SnappyProofs.CompressBlock.X86_64CompareWidth

namespace Snappy.CompressBlock.X86_64

open X86

def shortLiteralTag : Instr := ⟨.lea .d .rdx {index := some .rax, scale := .s4}, 7⟩

def literalTagged (s : Cpu) : Cpu :=
  { s with
    regs := s.regs.set .rdx (Value.trunc .d (s.regs.rax * 4))
    rip := s.rip + 7#64 }

set_option linter.unusedSimpArgs false in
theorem shortLiteralTag_eval (s : Cpu) (live : s.ms = none) :
    step shortLiteralTag s = literalTagged s := by
  simp [shortLiteralTag, step, Cpu.stopped, live, Op.lockIllegal, Cpu.setReg, Cpu.setRip,
    Ea.addr, Ea.offset, Scale.toVal, Regs.get, Value.writeView, literalTagged]

theorem literalTagged_low (s : Cpu) :
    (literalTagged s).regs.rdx.setWidth 8 = BitVec.ofNat 8 (4 * s.regs.rax.toNat) := by
  change (Value.trunc .d (s.regs.rax * 4)).setWidth 8 = _
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, truncateNat, BitVec.toNat_mul, Size.bits, BitVec.toNat_ofNat]
  change (s.regs.rax.toNat * 4 % 2 ^ 64) % 2 ^ 32 % 2 ^ 8 = 4 * s.regs.rax.toNat % 2 ^ 8
  omega

end Snappy.CompressBlock.X86_64

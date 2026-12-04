import SnappyProofs.Uncompress.RISCV64Branches

noncomputable section

namespace Snappy.Uncompress.RISCV64

open LeanRV64D LeanRV64D.Functions SnappyProofs.RISCV64Scalar
open Snappy.ReadLength.RISCV64 (afterWrite afterWriteView afterWrite_agrees afterWrite_mem afterWrite_system
  retireRTYPE retireITYPE retireLoadImmediate)

private theorem writes {m : RegisterMachine} {s : CPU} (regs : RegistersAgree m s)
    {width : Nat} {ins : instruction} {dest : Reg} {value : Addr}
    (run : (retireScalar width ins).run m = .ok true (afterWrite m s width dest value)) :
    RegisterRetires m width ins ((s.put dest value).advance width) :=
  ⟨_, run, afterWrite_agrees regs _ _ _, afterWrite_mem _ _ _ _ _, afterWrite_system _ _ _ _ _⟩

theorem retireSub (m : RegisterMachine) (s : CPU) (regs : RegistersAgree m s) (dest left right : Reg) :
    RegisterRetires m 4 (.RTYPE (.Regidx right, .Regidx left, .Regidx dest, .SUB))
      ((s.put dest (s.reg left - s.reg right)).advance 4) :=
  writes regs (retireRTYPE m s regs dest left right .SUB)

theorem retireADDI (m : RegisterMachine) (s : CPU) (regs : RegistersAgree m s)
    (dest src : Reg) (imm : BitVec 12) :
    RegisterRetires m 4 (.ITYPE (imm, .Regidx src, .Regidx dest, .ADDI))
      ((s.put dest (s.reg src + imm.signExtend 64)).advance 4) :=
  writes regs (retireITYPE m s regs dest src imm .ADDI)

theorem retireLI (m : RegisterMachine) (s : CPU) (regs : RegistersAgree m s) (dest : Reg) (imm : BitVec 6) :
    RegisterRetires m 2 (.C_LI (imm, .Regidx dest))
      ((s.put dest ((imm.signExtend 12).signExtend 64)).advance 2) :=
  writes regs (retireLoadImmediate m s regs dest imm)

end Snappy.Uncompress.RISCV64

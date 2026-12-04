import SnappyProofs.RISCV64Scalar

noncomputable section

namespace Snappy.FrameCompressSize.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open SnappyProofs.RISCV64Scalar

theorem expand_count_load :
    execute_C_LD 2 (.Cregidx 2) (.Cregidx 4) =
      .ExecuteAs (.LOAD (16, .Regidx 10, .Regidx 12, false, 8)) := rfl

theorem expand_limit_upper :
    execute_C_LUI 16 (.Regidx 5) = .ExecuteAs (.UTYPE (16, .Regidx 5, .LUI)) := rfl

theorem expand_limit_subtract :
    execute_C_ADDI 63 (.Regidx 5) =
      .ExecuteAs (.ITYPE (4095, .Regidx 5, .Regidx 5, .ADDI)) := rfl

theorem expand_add_count :
    execute_C_ADD (.Regidx 5) (.Regidx 12) =
      .ExecuteAs (.RTYPE (.Regidx 12, .Regidx 5, .Regidx 5, .ADD)) := rfl

theorem expand_multiply_overhead :
    execute_C_SLLI 3 (.Regidx 5) =
      .ExecuteAs (.SHIFTIOP (3, .Regidx 5, .Regidx 5, .SLLI)) := rfl

theorem expand_status (status : BitVec 6) :
    execute_C_LI status (.Regidx 10) =
      .ExecuteAs (.ITYPE (status.signExtend 12, .Regidx 0, .Regidx 10, .ADDI)) := rfl

theorem expand_return :
    execute_C_JR (.Regidx 1) = .ExecuteAs (.JALR (0, .Regidx 1, .Regidx 0)) := rfl

theorem load_limit_upper (machine : RegisterMachine) :
    (execute_UTYPE 16 (.Regidx 5) .LUI).run machine =
      .ok (.Retire_Success ()) (writeGpr machine 5 65536) := by
  simp only [execute_UTYPE, run_bind, run_pure, run_writeGpr, RETIRE_SUCCESS]
  rfl

theorem retire_limit_upper (m : RegisterMachine) (s : CPU) (view : RegistersAgree m s) :
    RegisterRetires m 2 (.C_LUI (16, .Regidx 5)) ((s.put 5 65536).advance 2) := by
  apply retire_expanded_register_write m s view 2 _ (.UTYPE (16, .Regidx 5, .LUI))
  · rfl
  · exact load_limit_upper _

theorem retire_limit_subtract (m : RegisterMachine) (s : CPU) (view : RegistersAgree m s) :
    RegisterRetires m 2 (.C_ADDI (63, .Regidx 5)) ((s.put 5 (s.reg 5 - 1#64)).advance 2) := by
  apply retire_expanded_register_write m s view 2 _ (.ITYPE (4095, .Regidx 5, .Regidx 5, .ADDI))
  · rfl
  · rw [BitVec.sub_eq_add_neg]
    exact run_ITYPE _ s (view.next (s.advance 2).pc) 5 5 4095 .ADDI

theorem retire_add_count (m : RegisterMachine) (s : CPU) (view : RegistersAgree m s) :
    RegisterRetires m 2 (.C_ADD (.Regidx 5, .Regidx 12))
      ((s.put 5 (s.reg 5 + s.reg 12)).advance 2) := by
  apply retire_expanded_register_write m s view 2 _ (.RTYPE (.Regidx 12, .Regidx 5, .Regidx 5, .ADD))
  · rfl
  · exact run_RTYPE _ s (view.next (s.advance 2).pc) 5 5 12 .ADD

theorem retire_round_chunks (m : RegisterMachine) (s : CPU) (view : RegistersAgree m s) :
    RegisterRetires m 4 (.SHIFTIOP (16, .Regidx 5, .Regidx 5, .SRLI))
      ((s.put 5 (s.reg 5 >>> 16)).advance 4) := by
  apply retire_register_write m s view 4 _ 5 (s.reg 5 >>> 16)
  exact run_SHIFTIOP _ s (view.next (s.advance 4).pc) 5 5 16 .SRLI

theorem retire_multiply_overhead (m : RegisterMachine) (s : CPU) (view : RegistersAgree m s) :
    RegisterRetires m 2 (.C_SLLI (3, .Regidx 5)) ((s.put 5 (s.reg 5 <<< 3)).advance 2) := by
  apply retire_expanded_register_write m s view 2 _ (.SHIFTIOP (3, .Regidx 5, .Regidx 5, .SLLI))
  · rfl
  · exact run_SHIFTIOP _ s (view.next (s.advance 2).pc) 5 5 3 .SLLI

theorem retire_add_headers (m : RegisterMachine) (s : CPU) (view : RegistersAgree m s) :
    RegisterRetires m 4 (.ITYPE (34, .Regidx 5, .Regidx 5, .ADDI))
      ((s.put 5 (s.reg 5 + 34#64)).advance 4) := by
  apply retire_register_write m s view 4 _ 5 (s.reg 5 + 34#64)
  exact run_ITYPE _ s (view.next (s.advance 4).pc) 5 5 34 .ADDI

end Snappy.FrameCompressSize.RISCV64

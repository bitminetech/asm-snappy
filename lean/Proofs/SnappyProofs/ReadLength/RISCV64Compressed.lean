import SnappyProofs.RISCV64Scalar

noncomputable section

namespace Snappy.ReadLength.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 SnappyProofs.RISCV64Scalar

/-- The leaf's compressed immediate and memory instructions expand through
the pinned Sail dispatcher, with the same PC displacement as their encodings. -/
theorem cLoadStart (m : RegisterMachine) :
    (execute (.C_LD (0, .Cregidx 2, .Cregidx 4))).run m =
      .ok (.ExecuteAs (.LOAD (0, .Regidx 10, .Regidx 12, false, 8))) m := rfl

theorem cLoadCount (m : RegisterMachine) :
    (execute (.C_LD (1, .Cregidx 2, .Cregidx 5))).run m =
      .ok (.ExecuteAs (.LOAD (8, .Regidx 10, .Regidx 13, false, 8))) m := rfl

theorem cStoreValue (m : RegisterMachine) :
    (execute (.C_SD (0, .Cregidx 3, .Cregidx 6))).run m =
      .ok (.ExecuteAs (.STORE (0, .Regidx 14, .Regidx 11, 8))) m := rfl

theorem cLoadImmediate (m : RegisterMachine) (imm : BitVec 6) (r : Reg) :
    (execute (.C_LI (imm, .Regidx r))).run m =
      .ok (.ExecuteAs (.ITYPE (imm.signExtend 12, .Regidx 0, .Regidx r, .ADDI))) m := rfl

theorem cAddImmediate (m : RegisterMachine) (imm : BitVec 6) (r : Reg) :
    (execute (.C_ADDI (imm, .Regidx r))).run m =
      .ok (.ExecuteAs (.ITYPE (imm.signExtend 12, .Regidx r, .Regidx r, .ADDI))) m := rfl

theorem cReturn (m : RegisterMachine) :
    (execute (.C_JR (.Regidx 1))).run m =
      .ok (.ExecuteAs (.JALR (0, .Regidx 1, .Regidx 0))) m := rfl

theorem cRetry (m : RegisterMachine) :
    (execute (.C_J (-24))).run m =
      .ok (.ExecuteAs (.JAL (-48, .Regidx 0))) m := rfl

theorem run_JAL_zero (m : RegisterMachine) (s : CPU) (h : RegistersAgree m s)
    (imm : BitVec 21) (link misaValue : Addr)
    (hlink : m.regs.get? .nextPC = some link)
    (haligned : Sail.BitVec.access (s.pc + imm.signExtend 64) 0 = 0#1)
    (hmisa : m.regs.get? .misa = some misaValue) (hzca : _get_Misa_C misaValue = 1#1) :
    (execute_JAL imm (.Regidx 0)).run m =
      .ok (.Retire_Success ()) (setNextPC m (s.pc + imm.signExtend 64)) := by
  have jump := run_jump_to m _ misaValue haligned hmisa hzca
  have nextPC : (get_next_pc ()).run m = .ok link m := run_readRegister _ .nextPC _ hlink
  have pc := run_readRegister m .PC s.pc h.pc
  have extendImm : sign_extend (m := 64) imm = imm.signExtend 64 := by
    simp [sign_extend, Sail.BitVec.signExtend]
  unfold execute_JAL
  rw [run_bind_ok _ _ _ _ _ nextPC, run_bind_ok _ _ _ _ _ pc,
    extendImm, run_bind_ok _ _ _ _ _ jump]
  have zero := run_writeGpr (setNextPC m (s.pc + imm.signExtend 64)) 0 link
  change (wX_bits (.Regidx 0) link >>= fun _ => pure (ExecutionResult.Retire_Success ())).run _ = _
  rw [run_bind_ok _ _ _ _ _ zero]
  rfl

end Snappy.ReadLength.RISCV64

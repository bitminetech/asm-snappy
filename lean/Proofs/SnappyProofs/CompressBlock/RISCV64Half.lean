import SnappyProofs.RISCV64Memory

noncomputable section

namespace Snappy.CompressBlock.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Sail.ConcurrencyInterfaceV1.PreSail SnappyProofs.RISCV64Scalar

set_option linter.unusedSimpArgs false

local macro "simpState" "[" args:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| simp [$args,*, SailME.run, PreSailME.run, ExceptT.run, ExceptT.mk,
    ExceptT.bind, ExceptT.bindCont, ExceptT.pure, ExceptT.lift, liftM, MonadLiftT.monadLift,
    MonadLift.monadLift, Functor.map, EStateM.map, EStateM.run, bind, EStateM.bind,
    pure, EStateM.pure, PreSail.readReg, get, MonadState.get, getThe, MonadStateOf.get,
    EStateM.get])

private theorem half_address (m : RegisterMachine) (s : CPU) (base : Reg) (offset : Addr)
    (access : MemoryAccessType mem_payload) (scalar : access = .Load .Data ∨ access = .Store .Data)
    (bare : BareMachine m) (mask : m.regs.get? Register.mseccfg = some 0) (regs : RegistersAgree m s) :
    (get_transformed_data_addr (.Regidx base) offset access 2).run m =
      .ok (.Ext_DataAddr_OK (.Virtaddr (s.reg base + offset))) m := by
  have read := run_readGpr m s regs base
  have addr := transformDataAddress_bare m (s.reg base + offset) access scalar bare mask
  simp only [EStateM.run] at read addr
  simpState [get_transformed_data_addr, ext_data_get_addr, read, addr]

/-- LHU reads the two accessible RAM lanes and zero-extends the result. -/
theorem execute_LHU (m : RegisterMachine) (s : CPU) (memory : Memory)
    (base dst : Reg) (imm : BitVec 12) (bare : BareMachine m) (regs : RegistersAgree m s)
    (agree : RAMAgrees memory m) :
    let a := s.reg base + imm.signExtend 64
    ScalarDataRAM m a 2 → PhysicalRAM m a 2 (.Load .Data) →
    (within_mmio_readable (.Physaddr a) 2).run m = .ok false m → memory.canRead a 2 = true →
    (execute_LOAD imm (.Regidx base) (.Regidx dst) true 2).run m =
      .ok (.Retire_Success ()) (writeGpr m dst ((memory.read16 a).zeroExtend 64)) := by
  intro a dataRAM ram ordinary allowed
  have adr := half_address m s base (imm.signExtend 64) (.Load .Data)
    (Or.inl rfl) bare dataRAM.noPointerMask regs
  have val := vmem_read_addr_RAM memory m a 2 (by decide) bare dataRAM ram ordinary agree allowed
  have read :
      (vmem_read (.Regidx base) (imm.signExtend 64) 2 (.Load .Data) false false false).run m =
        .ok (.Ok (readValue memory a 2)) m := by
    simp only [EStateM.run, a] at adr val
    simpState [vmem_read, adr, val]
    rfl
  have wr := run_writeGpr m dst (extend_value true (readValue memory a 2))
  have extended : extend_value true (readValue memory a 2) = (memory.read16 a).zeroExtend 64 := by
    simp [extend_value, zero_extend, Sail.BitVec.zeroExtend, readValue_two]
  rw [extended] at wr
  simp only [EStateM.run] at read wr
  simpState [execute_LOAD, PreSail.assert, Functions.xlen_bytes, sign_extend, Sail.BitVec.signExtend,
    read, wr, RETIRE_SUCCESS, extend_value, zero_extend, Sail.BitVec.zeroExtend, readValue_two]

/-- SH replaces exactly its two RAM lanes using the low sixteen source bits. -/
theorem execute_SH (m : RegisterMachine) (s : CPU) (base src : Reg) (imm : BitVec 12)
    (bare : BareMachine m) (regs : RegistersAgree m s) :
    let a := s.reg base + imm.signExtend 64
    ScalarDataRAM m a 2 → PhysicalRAM m a 2 (.Store .Data) →
    (within_mmio_writable (.Physaddr a) 2).run m = .ok false m →
    (execute_STORE imm (.Regidx src) (.Regidx base) 2).run m =
      .ok (.Retire_Success ()) (putByteList m (storeBytes (n := 2) a ((s.reg src).setWidth 16))) := by
  intro a dataRAM ram ordinary
  let v := (s.reg src).setWidth 16
  have adr := half_address m s base (imm.signExtend 64) (.Store .Data)
    (Or.inr rfl) bare dataRAM.noPointerMask regs
  have val := vmem_write_addr_RAM m a 2 v (by decide) bare dataRAM ram ordinary
  have write :
      (vmem_write (.Regidx base) (imm.signExtend 64) 2 v (.Store .Data) false false false).run m =
        .ok (.Ok true) (putByteList m (storeBytes (n := 2) a v)) := by
    simp only [EStateM.run, a] at adr val
    simpState [vmem_write, adr, val]
    rfl
  have rd := run_readGpr m s regs src
  simp only [EStateM.run] at write rd
  have slice : Sail.BitVec.extractLsb (s.reg src) 15 0 = v := by
    simp [v, Sail.BitVec.extractLsb, BitVec.extractLsb, BitVec.setWidth_eq_extractLsb']
  simpState [execute_STORE, PreSail.assert, Functions.xlen_bytes, sign_extend, Sail.BitVec.signExtend,
    rd, write, slice, RETIRE_SUCCESS]
  rfl

end Snappy.CompressBlock.RISCV64

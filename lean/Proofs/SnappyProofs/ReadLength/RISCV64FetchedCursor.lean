import SnappyProofs.ReadLength.RISCV64PrefixInvocation

noncomputable section

set_option maxHeartbeats 6000000

namespace Snappy.ReadLength.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 SnappyProofs.RISCV64Scalar

structure ReadOnlyCursor (call : CallState) (m : RegisterMachine) (s : CPU) (offset : Nat) : Prop where
  regs : RegistersAgree m s
  pc : s.pc = call.call.codeBase + BitVec.ofNat 64 offset
  memory : m.mem = call.machine.mem
  environment : SystemRegistersAgree call.machine m
  frame : RegisterFrame call.view s

theorem ReadOnlyCursor.write {call : CallState} {m : RegisterMachine} {s : CPU} {offset : Nat}
    (here : ReadOnlyCursor call m s offset) (bytes : Nat) (d : Reg) (value : Addr)
    (scratch : ¬PreservedRegister d) :
    ReadOnlyCursor call (afterWrite m s bytes d value) (afterWriteView s bytes d value) (offset + bytes) := by
  refine ⟨afterWrite_agrees here.regs bytes d value, ?_,
    (afterWrite_mem m s bytes d value).trans here.memory,
    here.environment.trans (afterWrite_system m s bytes d value), here.frame.write bytes d value scratch⟩
  change s.pc + BitVec.ofNat 64 bytes = _
  rw [here.pc, BitVec.ofNat_add, BitVec.add_assoc]

theorem writeFetched {call : CallState} (entry : Entry call) (policy : ReadOnlyFetchGrants call)
    {m : RegisterMachine} {s : CPU} {offset : Nat} (here : ReadOnlyCursor call m s offset)
    {code : Encoding} {instr : instruction} (reviewed : (offset, code, instr) ∈ reviewedSites)
    (even : (BitVec.ofNat 64 offset).toNat % 2 = 0) (d : Reg) (value : Addr)
    (scratch : ¬PreservedRegister d) (ran : (retireScalar code.width instr).run m = .ok true (afterWrite m s code.width d value)) :
    Retirement call.call.codeBase (site call.call.codeBase offset code.width (dataAccesses s instr))
      m (afterWrite m s code.width d value) ∧
    ReadOnlyCursor call (afterWrite m s code.width d value) (afterWriteView s code.width d value)
      (offset + code.width) :=
  ⟨retireReadOnly entry policy reviewed here.regs here.pc here.memory here.environment even ran,
    here.write code.width d value scratch⟩

def branchOffset (offset change : Nat) (s : CPU) (r q : Reg) (op : bop) : Nat :=
  if branchTaken op (s.reg r) (s.reg q) then offset + change else offset + 4

/-- A real fetched branch selects one of its two encoded instruction PCs. -/
theorem branchFetched {call : CallState} (entry : Entry call) (policy : ReadOnlyFetchGrants call)
    {m : RegisterMachine} {s : CPU} {offset delta : Nat} (here : ReadOnlyCursor call m s offset)
    {word : BitVec 32} {imm : BitVec 13} {r q : Reg} {op : bop}
    (reviewed : (offset, .base word, .BTYPE (imm, .Regidx q, .Regidx r, op)) ∈ reviewedSites)
    (loaded : imm.signExtend 64 = BitVec.ofNat 64 delta)
    (even : (BitVec.ofNat 64 offset).toNat % 2 = 0)
    (targetEven : (BitVec.ofNat 64 (offset + delta)).toNat % 2 = 0) :
    ∃ t, Retirement call.call.codeBase (site call.call.codeBase offset 4) m t ∧
      ReadOnlyCursor call t (branchView s r q imm op) (branchOffset offset delta s r q op) := by
  have aligned : pcEven (s.pc + imm.signExtend 64) := by
    rw [here.pc, loaded, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact pcEven_offset entry.codeAlign targetEven
  have misa := (here.environment .misa (by unfold IsSystemRegister; decide +kernel)).trans entry.isa
  obtain ⟨t, run, fresh, mem, env⟩ := branchRun here.regs r q imm op aligned misa
  obtain ⟨next, ran, after⟩ := run
  have action := (show next = t from after) ▸ ran
  refine ⟨t, retireReadOnly entry policy reviewed here.regs here.pc here.memory here.environment even action,
    fresh, ?_, mem.trans here.memory, here.environment.trans env, here.frame⟩
  unfold branchView afterBranchView branchOffset
  simp only
  rw [here.pc, loaded]
  split <;> simp only [BitVec.ofNat_add, BitVec.add_assoc]

end Snappy.ReadLength.RISCV64

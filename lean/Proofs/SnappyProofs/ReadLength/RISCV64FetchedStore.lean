import SnappyProofs.ReadLength.RISCV64WritableFetch

noncomputable section

namespace Snappy.ReadLength.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 SnappyProofs.RISCV64Scalar

set_option maxHeartbeats 6000000

theorem storeFetched {call : CallState} (entry : Entry call) (policy : WritableFetchGrants call)
    {memory : Memory} {m : RegisterMachine} {s : CPU} {reviewed : ReviewedSite}
    (known : reviewed ∈ reviewedSites) (here : LoadedCursor call memory m s reviewed.1)
    {rs src : Reg} {imm : BitVec 12} {offset : Nat}
    (shape : expands reviewed.2.2 (.STORE (imm, .Regidx src, .Regidx rs, 8)) reviewed.2.1.width)
    (event : dataAccesses s reviewed.2.2 = [⟨.write, s.reg rs + imm.signExtend 64, 8⟩])
    (even : (BitVec.ofNat 64 reviewed.1).toNat % 2 = 0)
    (base : s.reg rs = call.call.output.base) (immediate : imm.signExtend 64 = BitVec.ofNat 64 offset)
    (inside : offset + 8 ≤ call.call.output.size)
    (allowed : WriteGrant memory (seeded m s reviewed.2.1.width) (s.reg rs + imm.signExtend 64) 8) :
    let a := s.reg rs + imm.signExtend 64
    let bytes := reviewed.2.1.width
    ∃ t, Retirement call.call.codeBase (site call.call.codeBase reviewed.1 bytes [⟨.write, a, 8⟩]) m t ∧
      LoadedCursor call (memory.write64 a (s.reg src)) t (s.advance bytes) (reviewed.1 + bytes) ∧
      StoreFrame m t a 8 := by
  dsimp only
  obtain ⟨t, path, regs, ram, env, outside⟩ := storeRun m s memory here.registers here.ram .double
    rs src imm reviewed.2.2 reviewed.2.1.width shape allowed
  obtain ⟨next, ran, final⟩ := path
  have ran' := (show next = t from final) ▸ ran
  have retired := loadedRetirement entry policy known here even ran'
  rw [event] at retired
  refine ⟨t, retired, ⟨regs, ?_, ?_, ?_, ram, here.environment.trans env, here.frame⟩, outside⟩
  · change s.pc + BitVec.ofNat 64 reviewed.2.1.width = _
    rw [here.pc, BitVec.ofNat_add, BitVec.add_assoc]
  · rw [base, immediate]
    exact storedWord_keepsImage entry here.image inside
  · intro a code
    rw [base, immediate, storedWord_keepsCode entry inside code]
    exact here.cells a code

end Snappy.ReadLength.RISCV64

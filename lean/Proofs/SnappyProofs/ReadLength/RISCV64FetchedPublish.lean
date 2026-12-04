import SnappyProofs.ReadLength.RISCV64FetchedStore
import SnappyProofs.ReadLength.RISCV64FetchedStatus

noncomputable section

namespace Snappy.ReadLength.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 SnappyProofs.RISCV64Scalar

set_option maxHeartbeats 9000000

private theorem reviewed60 :
    (60, .compressed 0xe198#16, .C_SD (0, .Cregidx 3, .Cregidx 6)) ∈ reviewedSites :=
  List.getElem_mem (l := reviewedSites) (by decide +kernel : 20 < reviewedSites.length)

private theorem reviewed62 :
    (62, .base 0x0105b423#32, .STORE (8, .Regidx 16, .Regidx 11, 8)) ∈ reviewedSites :=
  List.getElem_mem (l := reviewedSites) (by decide +kernel : 21 < reviewedSites.length)

theorem publishFetched {call : CallState} (entry : Entry call) (policy : WritableFetchGrants call)
    (grants : AccessGrants call) {m : RegisterMachine} {s : CPU} (here : LoadedCursor call call.memory m s 60)
    (output : s.reg 11#5 = call.call.output.base) :
    let dst := call.call.output.base
    let firstMemory := call.memory.write64 dst (s.reg 14#5)
    let published := firstMemory.write64 (dst + 8#64) (s.reg 16#5)
    ∃ t, FetchedPath call.call.codeBase [site call.call.codeBase 60 2 [⟨.write, dst, 8⟩],
        site call.call.codeBase 62 4 [⟨.write, dst + 8#64, 8⟩]] m t ∧
      LoadedCursor call published t (s.advance 6) 66 ∧ StoreFrame m t dst 16 := by
  dsimp only
  have zero : (0 : BitVec 12).signExtend 64 = 0#64 := by decide +kernel
  have eight : (8 : BitVec 12).signExtend 64 = 8#64 := by decide +kernel
  have allowFirst : WriteGrant call.memory (seeded m s 2) (s.reg 11#5 + (0 : BitVec 12).signExtend 64) 8 := by
    rw [output, zero, BitVec.add_zero]
    exact grants.output _ (here.environment.trans (SystemRegistersAgree.setNextPC m _))
  have first := storeFetched entry policy reviewed60 here (rs := 11#5) (src := 14#5) (imm := 0)
    (offset := 0) (.inr ⟨rfl, fun _ => rfl⟩) (by
      change dataAccesses s (.C_SD (0, .Cregidx 3, .Cregidx 6)) = _
      rw [zero]
      rfl) (by decide) output (by decide +kernel) (by have size := entry.outputSize; omega) allowFirst
  rw [zero, BitVec.add_zero, output] at first
  obtain ⟨a, published, ready, firstFrame⟩ := first
  let av := s.advance 2
  let firstMemory := call.memory.write64 call.call.output.base (s.reg 14#5)
  have nextOutput : av.reg 11#5 = call.call.output.base := output
  have allowSecond : WriteGrant firstMemory (seeded a av 4)
      (av.reg 11#5 + (8 : BitVec 12).signExtend 64) 8 := by
    rw [nextOutput, eight]
    exact grants.outputCount _ _ (ready.environment.trans (SystemRegistersAgree.setNextPC a _))
  have second := storeFetched entry policy reviewed62 ready (rs := 11#5) (src := 16#5) (imm := 8)
    (offset := 8) (.inl ⟨rfl, rfl⟩) rfl (by decide) nextOutput (by decide +kernel)
    (by have size := entry.outputSize; omega) allowSecond
  change ∃ t, Retirement call.call.codeBase
      (site call.call.codeBase 62 4 [⟨.write, av.reg 11#5 + (8 : BitVec 12).signExtend 64, 8⟩]) a t ∧
    LoadedCursor call (firstMemory.write64 (av.reg 11#5 + (8 : BitVec 12).signExtend 64) (s.reg 16#5))
      t (av.advance 4) 66 ∧ StoreFrame a t (av.reg 11#5 + (8 : BitVec 12).signExtend 64) 8 at second
  rw [eight, nextOutput] at second
  obtain ⟨t, stored, final, secondFrame⟩ := second
  have advanced : av.advance 4 = s.advance 6 := by simp [av, CPU.advance, BitVec.add_assoc]
  rw [advanced] at final
  refine ⟨t, .step published (.step stored (.refl _ _)), final, ?_⟩
  intro address outside
  have noWrap := entry.outputValid
  unfold Region.valid at noWrap
  have bounded := entry.outputSize
  have secondAddress : (call.call.output.base + 8#64).toNat = call.call.output.base.toNat + 8 := by
    rw [BitVec.toNat_add]
    change (call.call.output.base.toNat + 8) % 2 ^ 64 = _
    exact Nat.mod_eq_of_lt (by omega)
  rw [secondFrame address (by rw [secondAddress]; omega), firstFrame address (by omega)]

end Snappy.ReadLength.RISCV64

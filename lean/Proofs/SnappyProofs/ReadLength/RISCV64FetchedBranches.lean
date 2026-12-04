import SnappyProofs.ReadLength.RISCV64FetchedCursor

noncomputable section

set_option maxHeartbeats 6000000

namespace Snappy.ReadLength.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 SnappyProofs.RISCV64Scalar

private theorem reviewed10 :
    (10, .base 0x02d87e63#32, .BTYPE (60, .Regidx 13, .Regidx 16, .BGEU)) ∈ reviewedSites :=
  List.getElem_mem (l := reviewedSites) (by decide +kernel : 5 < reviewedSites.length)

theorem atBounds {call : CallState} (entry : Entry call) (policy : ReadOnlyFetchGrants call)
    {m : RegisterMachine} {s : CPU} (here : ReadOnlyCursor call m s 10)  :
    ∃ t, Retirement call.call.codeBase (site call.call.codeBase 10 4) m t ∧
      ReadOnlyCursor call t (branchView s 16#5 13#5 60 .BGEU)
        (if (s.reg 16#5).toNat < (s.reg 13#5).toNat then 14 else 70) := by
  obtain ⟨t, retired, cursor⟩ := branchFetched (delta := 60) entry policy here reviewed10
    (by decide +kernel) (by decide) (by decide)
  refine ⟨t, retired, ?_⟩
  change ReadOnlyCursor call t (branchView s 16#5 13#5 60 .BGEU)
    (branchOffset 10 60 s 16#5 13#5 .BGEU) at cursor
  by_cases h : (s.reg 16#5).toNat < (s.reg 13#5).toNat
  · have reverse : ¬(s.reg 13#5).toNat ≤ (s.reg 16#5).toNat := by omega
    simpa [branchOffset, branchTaken, h, reverse] using cursor
  · have reverse : (s.reg 13#5).toNat ≤ (s.reg 16#5).toNat := by omega
    simpa [branchOffset, branchTaken, h, reverse] using cursor

private theorem reviewed26 :
    (26, .base 0x00579563#32, .BTYPE (10, .Regidx 5, .Regidx 15, .BNE)) ∈ reviewedSites :=
  List.getElem_mem (l := reviewedSites) (by decide +kernel : 10 < reviewedSites.length)

theorem atFifth {call : CallState} (entry : Entry call) (policy : ReadOnlyFetchGrants call)
    {m : RegisterMachine} {s : CPU} (here : ReadOnlyCursor call m s 26) (threshold : s.reg 5#5 = 28#64) :
    ∃ t, Retirement call.call.codeBase (site call.call.codeBase 26 4) m t ∧
      ReadOnlyCursor call t (branchView s 15#5 5#5 10 .BNE)
        (if s.reg 15#5 = 28#64 then 30 else 36) := by
  obtain ⟨t, retired, cursor⟩ := branchFetched (delta := 10) entry policy here reviewed26
    (by decide +kernel) (by decide) (by decide)
  refine ⟨t, retired, ?_⟩
  change ReadOnlyCursor call t (branchView s 15#5 5#5 10 .BNE)
    (branchOffset 26 10 s 15#5 5#5 .BNE) at cursor
  by_cases h : s.reg 15#5 = 28#64 <;> simpa [branchOffset, branchTaken, threshold, h] using cursor

private theorem reviewed32 :
    (32, .base 0x0258f363#32, .BTYPE (38, .Regidx 5, .Regidx 17, .BGEU)) ∈ reviewedSites :=
  List.getElem_mem (l := reviewedSites) (by decide +kernel : 12 < reviewedSites.length)

theorem atOverflow {call : CallState} (entry : Entry call) (policy : ReadOnlyFetchGrants call)
    {m : RegisterMachine} {s : CPU} (here : ReadOnlyCursor call m s 32) (threshold : s.reg 5#5 = 16#64) :
    ∃ t, Retirement call.call.codeBase (site call.call.codeBase 32 4) m t ∧
      ReadOnlyCursor call t (branchView s 17#5 5#5 38 .BGEU)
        (if 16 ≤ (s.reg 17#5).toNat then 70 else 36) := by
  obtain ⟨t, retired, cursor⟩ := branchFetched (delta := 38) entry policy here reviewed32
    (by decide +kernel) (by decide) (by decide)
  refine ⟨t, retired, ?_⟩
  change ReadOnlyCursor call t (branchView s 17#5 5#5 38 .BGEU)
    (branchOffset 32 38 s 17#5 5#5 .BGEU) at cursor
  simpa [branchOffset, branchTaken, threshold] using cursor

private theorem reviewed52 :
    (52, .base 0x0068e463#32, .BTYPE (8, .Regidx 6, .Regidx 17, .BLTU)) ∈ reviewedSites :=
  List.getElem_mem (l := reviewedSites) (by decide +kernel : 17 < reviewedSites.length)

theorem atContinuation {call : CallState} (entry : Entry call) (policy : ReadOnlyFetchGrants call)
    {m : RegisterMachine} {s : CPU} (here : ReadOnlyCursor call m s 52) (threshold : s.reg 6#5 = 128#64) :
    ∃ t, Retirement call.call.codeBase (site call.call.codeBase 52 4) m t ∧
      ReadOnlyCursor call t (branchView s 17#5 6#5 8 .BLTU)
        (if (s.reg 17#5).toNat < 128 then 60 else 56) := by
  obtain ⟨t, retired, cursor⟩ := branchFetched (delta := 8) entry policy here reviewed52
    (by decide +kernel) (by decide) (by decide)
  refine ⟨t, retired, ?_⟩
  change ReadOnlyCursor call t (branchView s 17#5 6#5 8 .BLTU)
    (branchOffset 52 8 s 17#5 6#5 .BLTU) at cursor
  simpa [branchOffset, branchTaken, threshold] using cursor

private theorem reviewed56 :
    (56, .compressed 0x079d#16, .C_ADDI (7, .Regidx 15)) ∈ reviewedSites :=
  List.getElem_mem (l := reviewedSites) (by decide +kernel : 18 < reviewedSites.length)

private theorem reviewed58 :
    (58, .compressed 0xbfc1#16, .C_J (-24)) ∈ reviewedSites :=
  List.getElem_mem (l := reviewedSites) (by decide +kernel : 19 < reviewedSites.length)

theorem retryFetched {call : CallState} (entry : Entry call) (policy : ReadOnlyFetchGrants call)
    {m : RegisterMachine} {s : CPU} (here : ReadOnlyCursor call m s 56) :
    let a := afterWrite m s 2 15#5 (s.reg 15#5 + 7#64)
    let av := afterWriteView s 2 15#5 (s.reg 15#5 + 7#64)
    let target := call.call.codeBase + 10#64
    let finish := afterJump a av target
    FetchedPath call.call.codeBase [site call.call.codeBase 56 2, site call.call.codeBase 58 2] m finish ∧
      ReadOnlyCursor call finish { av with pc := target } 10 := by
  dsimp only
  let a := afterWrite m s 2 15#5 (s.reg 15#5 + 7#64)
  let av := afterWriteView s 2 15#5 (s.reg 15#5 + 7#64)
  have seven : ((7 : BitVec 6).signExtend 12).signExtend 64 = 7#64 := by decide +kernel
  have step := retireAddImmediate m s here.regs 15#5 7
  rw [seven] at step
  obtain ⟨first, ready⟩ := writeFetched entry policy here reviewed56 (by decide) 15#5
    (s.reg 15#5 + 7#64) (by unfold PreservedRegister; decide +kernel) step
  change ReadOnlyCursor call a av 58 at ready
  let target := call.call.codeBase + 10#64
  have atTarget : av.pc + (-48 : BitVec 21).signExtend 64 = target := by
    rw [ready.pc, BitVec.add_assoc]
    rfl
  have aligned : pcEven target := pcEven_offset entry.codeAlign (delta := 10#64) (by decide)
  have isa := (ready.environment .misa (by unfold IsSystemRegister; decide +kernel)).trans entry.isa
  have path := retryRun ready.regs isa (atTarget.symm ▸ aligned)
  rw [atTarget] at path
  obtain ⟨next, ran, eq⟩ := path
  have jump := (show next = afterJump a av target from eq) ▸ ran
  have second := retireReadOnly entry policy reviewed58 ready.regs ready.pc
    ready.memory ready.environment (by decide) jump
  have kept := afterJump_keeps a av target
  exact ⟨.step first (.step second (.refl _ _)), afterJump_agrees ready.regs target,
    rfl, kept.1.trans ready.memory, ready.environment.trans kept.2, ready.frame⟩

end Snappy.ReadLength.RISCV64

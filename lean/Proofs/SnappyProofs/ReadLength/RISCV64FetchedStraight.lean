import SnappyProofs.ReadLength.RISCV64FetchedCursor

noncomputable section

set_option maxHeartbeats 6000000

namespace Snappy.ReadLength.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 SnappyProofs.RISCV64Scalar

private theorem zeroReg (s : CPU) : s.reg 0#5 = 0#64 := reg_zero s

private theorem reviewed22 :
    (22, .compressed 0x0805#16, .C_ADDI (1, .Regidx 16)) ∈ reviewedSites :=
  List.getElem_mem (l := reviewedSites) (by decide +kernel : 8 < reviewedSites.length)

private theorem reviewed24 :
    (24, .compressed 0x42f1#16, .C_LI (28, .Regidx 5)) ∈ reviewedSites :=
  List.getElem_mem (l := reviewedSites) (by decide +kernel : 9 < reviewedSites.length)

private theorem reviewed30 :
    (30, .compressed 0x42c1#16, .C_LI (16, .Regidx 5)) ∈ reviewedSites :=
  List.getElem_mem (l := reviewedSites) (by decide +kernel : 11 < reviewedSites.length)

private theorem reviewed36 :
    (36, .base 0x07f8f293#32, .ITYPE (127, .Regidx 17, .Regidx 5, .ANDI)) ∈ reviewedSites :=
  List.getElem_mem (l := reviewedSites) (by decide +kernel : 13 < reviewedSites.length)

private theorem reviewed40 :
    (40, .base 0x00f292b3#32, .RTYPE (.Regidx 15, .Regidx 5, .Regidx 5, .SLL)) ∈ reviewedSites :=
  List.getElem_mem (l := reviewedSites) (by decide +kernel : 14 < reviewedSites.length)

private theorem reviewed44 :
    (44, .base 0x00576733#32, .RTYPE (.Regidx 5, .Regidx 14, .Regidx 14, .OR)) ∈ reviewedSites :=
  List.getElem_mem (l := reviewedSites) (by decide +kernel : 15 < reviewedSites.length)

private theorem reviewed48 :
    (48, .base 0x08000313#32, .ITYPE (128, .Regidx 0, .Regidx 6, .ADDI)) ∈ reviewedSites :=
  List.getElem_mem (l := reviewedSites) (by decide +kernel : 16 < reviewedSites.length)

theorem bumpFetched {call : CallState} (entry : Entry call) (policy : ReadOnlyFetchGrants call)
    {m0 : RegisterMachine} {v0 : CPU} (ready0 : ReadOnlyCursor call m0 v0 22) :
    let value0 := v0.reg 16#5 + 1#64
    let m1 := afterWrite m0 v0 2 16#5 value0
    let v1 := afterWriteView v0 2 16#5 value0
    let value1 := 28#64
    let m2 := afterWrite m1 v1 2 5#5 value1
    let v2 := afterWriteView v1 2 5#5 value1
    FetchedPath call.call.codeBase [site call.call.codeBase 22 2, site call.call.codeBase 24 2] m0 m2 ∧
      ReadOnlyCursor call m2 v2 26 := by
  dsimp only
  have one : ((1 : BitVec 6).signExtend 12).signExtend 64 = 1#64 := by decide +kernel
  have twentyEight : ((28 : BitVec 6).signExtend 12).signExtend 64 = 28#64 := by decide +kernel
  have ran0 := retireAddImmediate m0 v0 ready0.regs 16#5 1
  rw [one] at ran0
  obtain ⟨step0, ready1⟩ := writeFetched entry policy ready0 reviewed22 (by decide) 16#5 (v0.reg 16#5 + 1#64) (by unfold PreservedRegister; decide +kernel) ran0
  let m1 := afterWrite m0 v0 2 16#5 (v0.reg 16#5 + 1#64)
  let v1 := afterWriteView v0 2 16#5 (v0.reg 16#5 + 1#64)
  change ReadOnlyCursor call m1 v1 24 at ready1
  have ran1 := retireLoadImmediate m1 v1 ready1.regs 5#5 28
  rw [twentyEight] at ran1
  obtain ⟨step1, ready2⟩ := writeFetched entry policy ready1 reviewed24 (by decide) 5#5 (28#64) (by unfold PreservedRegister; decide +kernel) ran1
  let m2 := afterWrite m1 v1 2 5#5 (28#64)
  let v2 := afterWriteView v1 2 5#5 (28#64)
  change ReadOnlyCursor call m2 v2 26 at ready2
  exact ⟨(.step step0 (.step step1 (.refl _ _))), ready2⟩

theorem overflowPrepFetched {call : CallState} (entry : Entry call) (policy : ReadOnlyFetchGrants call)
    {m0 : RegisterMachine} {v0 : CPU} (ready0 : ReadOnlyCursor call m0 v0 30) :
    let value0 := 16#64
    let m1 := afterWrite m0 v0 2 5#5 value0
    let v1 := afterWriteView v0 2 5#5 value0
    FetchedPath call.call.codeBase [site call.call.codeBase 30 2] m0 m1 ∧
      ReadOnlyCursor call m1 v1 32 := by
  dsimp only
  have sixteen : ((16 : BitVec 6).signExtend 12).signExtend 64 = 16#64 := by decide +kernel
  have ran0 := retireLoadImmediate m0 v0 ready0.regs 5#5 16
  rw [sixteen] at ran0
  obtain ⟨step0, ready1⟩ := writeFetched entry policy ready0 reviewed30 (by decide) 5#5 (16#64) (by unfold PreservedRegister; decide +kernel) ran0
  let m1 := afterWrite m0 v0 2 5#5 (16#64)
  let v1 := afterWriteView v0 2 5#5 (16#64)
  change ReadOnlyCursor call m1 v1 32 at ready1
  exact ⟨(.step step0 (.refl _ _)), ready1⟩

theorem combineFetched {call : CallState} (entry : Entry call) (policy : ReadOnlyFetchGrants call)
    {m0 : RegisterMachine} {v0 : CPU} (ready0 : ReadOnlyCursor call m0 v0 36) :
    let value0 := v0.reg 17#5 &&& 127#64
    let m1 := afterWrite m0 v0 4 5#5 value0
    let v1 := afterWriteView v0 4 5#5 value0
    let value1 := v1.reg 5#5 <<< ((v1.reg 15#5).setWidth 6).toNat
    let m2 := afterWrite m1 v1 4 5#5 value1
    let v2 := afterWriteView v1 4 5#5 value1
    let value2 := v2.reg 14#5 ||| v2.reg 5#5
    let m3 := afterWrite m2 v2 4 14#5 value2
    let v3 := afterWriteView v2 4 14#5 value2
    let value3 := 128#64
    let m4 := afterWrite m3 v3 4 6#5 value3
    let v4 := afterWriteView v3 4 6#5 value3
    FetchedPath call.call.codeBase [site call.call.codeBase 36 4, site call.call.codeBase 40 4, site call.call.codeBase 44 4, site call.call.codeBase 48 4] m0 m4 ∧
      ReadOnlyCursor call m4 v4 52 := by
  dsimp only
  have ran0 := retireITYPE m0 v0 ready0.regs 5#5 17#5 127 .ANDI
  obtain ⟨step0, ready1⟩ := writeFetched entry policy ready0 reviewed36 (by decide) 5#5 (v0.reg 17#5 &&& 127#64) (by unfold PreservedRegister; decide +kernel) ran0
  let m1 := afterWrite m0 v0 4 5#5 (v0.reg 17#5 &&& 127#64)
  let v1 := afterWriteView v0 4 5#5 (v0.reg 17#5 &&& 127#64)
  change ReadOnlyCursor call m1 v1 40 at ready1
  have ran1 := retireRTYPE m1 v1 ready1.regs 5#5 5#5 15#5 .SLL
  obtain ⟨step1, ready2⟩ := writeFetched entry policy ready1 reviewed40 (by decide) 5#5 (v1.reg 5#5 <<< ((v1.reg 15#5).setWidth 6).toNat) (by unfold PreservedRegister; decide +kernel) ran1
  let m2 := afterWrite m1 v1 4 5#5 (v1.reg 5#5 <<< ((v1.reg 15#5).setWidth 6).toNat)
  let v2 := afterWriteView v1 4 5#5 (v1.reg 5#5 <<< ((v1.reg 15#5).setWidth 6).toNat)
  change ReadOnlyCursor call m2 v2 44 at ready2
  have ran2 := retireRTYPE m2 v2 ready2.regs 14#5 14#5 5#5 .OR
  obtain ⟨step2, ready3⟩ := writeFetched entry policy ready2 reviewed44 (by decide) 14#5 (v2.reg 14#5 ||| v2.reg 5#5) (by unfold PreservedRegister; decide +kernel) ran2
  let m3 := afterWrite m2 v2 4 14#5 (v2.reg 14#5 ||| v2.reg 5#5)
  let v3 := afterWriteView v2 4 14#5 (v2.reg 14#5 ||| v2.reg 5#5)
  change ReadOnlyCursor call m3 v3 48 at ready3
  have ran3 := retireITYPE m3 v3 ready3.regs 6#5 0#5 128 .ADDI
  change (retireScalar 4 (.ITYPE (128, .Regidx 0, .Regidx 6, .ADDI))).run m3 = EStateM.Result.ok true (afterWrite m3 v3 4 6#5 (v3.reg 0#5 + (128 : BitVec 12).signExtend 64)) at ran3
  rw [zeroReg v3] at ran3
  change (retireScalar 4 (.ITYPE (128, .Regidx 0, .Regidx 6, .ADDI))).run m3 = EStateM.Result.ok true (afterWrite m3 v3 4 6#5 (0#64 + (128 : BitVec 12).signExtend 64)) at ran3
  rw [BitVec.zero_add] at ran3
  obtain ⟨step3, ready4⟩ := writeFetched entry policy ready3 reviewed48 (by decide) 6#5 (128#64) (by unfold PreservedRegister; decide +kernel) ran3
  let m4 := afterWrite m3 v3 4 6#5 (128#64)
  let v4 := afterWriteView v3 4 6#5 (128#64)
  change ReadOnlyCursor call m4 v4 52 at ready4
  exact ⟨(.step step0 (.step step1 (.step step2 (.step step3 (.refl _ _))))), ready4⟩

end Snappy.ReadLength.RISCV64

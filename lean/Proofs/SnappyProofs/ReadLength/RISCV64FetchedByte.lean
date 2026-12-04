import SnappyProofs.ReadLength.RISCV64FetchedCursor

noncomputable section

set_option maxHeartbeats 6000000

namespace Snappy.ReadLength.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 SnappyProofs.RISCV64Scalar

private theorem reviewedAddress :
    (14, .base 0x010602b3#32, .RTYPE (.Regidx 16, .Regidx 12, .Regidx 5, .ADD)) ∈ reviewedSites := by
  exact List.getElem_mem (l := reviewedSites) (by decide +kernel : 6 < reviewedSites.length)

private theorem reviewedByte :
    (18, .base 0x0002c883#32, .LOAD (0, .Regidx 5, .Regidx 17, true, 1)) ∈ reviewedSites := by
  exact List.getElem_mem (l := reviewedSites) (by decide +kernel : 7 < reviewedSites.length)

theorem byteFetched {call : CallState} (entry : Entry call) (policy : ReadOnlyFetchGrants call)
    {m : RegisterMachine} {s : CPU} (here : ReadOnlyCursor call m s 14)
    (grants : AccessGrants call) (source : s.reg 12#5 = call.call.input.base)
    (within : (s.reg 16#5).toNat < call.call.bytes.length) :
    let added := addressState m s
    let av := addressView s
    let value := byteValue call.memory s
    let t := afterWrite added av 4 17 value
    FetchedPath call.call.codeBase [site call.call.codeBase 14 4,
      site call.call.codeBase 18 4 [⟨.read, byteAddress s, 1⟩]] m t ∧
    ReadOnlyCursor call t (afterWriteView av 4 17 value) 22 := by
  dsimp only
  let a := addressState m s
  let av := addressView s
  have write := retireRTYPE m s here.regs 5#5 12#5 16#5 .ADD
  obtain ⟨first, ready⟩ := writeFetched entry policy here reviewedAddress (by decide) 5
    (byteAddress s) (by unfold PreservedRegister; decide +kernel) write
  change ReadOnlyCursor call a av 18 at ready
  have actual : av.reg 5#5 = byteAddress s := rfl
  have cursor : BitVec.ofNat 64 (s.reg 16#5).toNat = s.reg 16#5 := by
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  let seededMachine := seeded a av 4
  have kept : SystemRegistersAgree call.machine seededMachine :=
    ready.environment.trans (SystemRegistersAgree.setNextPC a _)
  have readable := grants.bytes seededMachine ready.memory kept _ within
  rw [cursor, ← source] at readable
  have zero : (0 : BitVec 12).signExtend 64 = 0#64 := by decide +kernel
  have allowed : ReadGrant call.memory (seeded a av 4) (av.reg 5#5 + (0 : BitVec 12).signExtend 64)
      Width.byte.bytes := by
    rw [actual, zero, BitVec.add_zero]
    exact readable
  have ram : RAMAgrees call.memory a := by
    intro address h
    rw [ready.memory]
    exact entry.ram address h
  have load := loadRun a av call.memory ready.regs ram .byte 5#5 17#5 0 loadByteSlot.2 4
    (.inl ⟨rfl, rfl⟩) allowed
  rw [actual, zero, BitVec.add_zero] at load
  obtain ⟨path, _, _, _⟩ := load
  obtain ⟨endState, step, ending⟩ := path
  have ran := (show endState = afterWrite a av 4 17 (byteValue call.memory s) from ending) ▸ step
  obtain ⟨second, final⟩ :=
    writeFetched entry policy ready reviewedByte (by decide) 17 (byteValue call.memory s) (by unfold PreservedRegister; decide +kernel) ran
  change Retirement call.call.codeBase
    (site call.call.codeBase 18 4 [⟨.read, av.reg 5#5 + (0 : BitVec 12).signExtend 64, 1⟩]) a _ at second
  rw [actual, zero, BitVec.add_zero] at second
  exact ⟨.step first (.step second (.refl _ _)), final⟩

end Snappy.ReadLength.RISCV64

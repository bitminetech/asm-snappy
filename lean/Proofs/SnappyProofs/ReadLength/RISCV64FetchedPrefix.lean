import SnappyProofs.ReadLength.RISCV64Fetched

noncomputable section

namespace Snappy.ReadLength.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 SnappyProofs.RISCV64Scalar

private theorem singleRetirement {m t : RegisterMachine} {size : Nat} {ins : instruction}
    (path : DecodedPath [(size, ins)] m t) : (retireScalar size ins).run m = .ok true t := by
  obtain ⟨next, ran, endPath⟩ := path
  exact (show next = t from endPath) ▸ ran

/-- The first live fetch reads the reviewed compressed descriptor-load
instruction and retires it against the actual Sail RAM mapping. -/
theorem pointerFetched {p : Placement} {memory : Memory} {m : RegisterMachine} {s : CPU}
    (image : placedImage p memory) (ram : RAMAgrees memory m)
    (regs : RegistersAgree m s) (pc : s.pc = p.codeBase)
    (halfAligned : Sail.BitVec.access s.pc 0 = 0#1)
    (profile : Profile m) (bare : BareMachine m)
    (fetchGrant : FetchGrants memory m s.pc)
    (readGrant : ReadGrant memory (seeded m s 2) (s.reg 10#5) 8) :
    let value := memory.read64 (s.reg 10#5)
    let t := afterWrite m s 2 12 value
    Retirement p.codeBase (fetchAccesses s.pc (.compressed 0x6110#16) ++
      [⟨.read, s.reg 10#5, 8⟩]) m t ∧
      RegistersAgree t (afterWriteView s 2 12 value) ∧ RAMAgrees memory t ∧
      t.mem = m.mem ∧ SystemRegistersAgree m t := by
  let slot : ReviewedSite := (0, .compressed 0x6110#16, .C_LD (0, .Cregidx 2, .Cregidx 4))
  have member : slot ∈ reviewedSites := List.mem_cons_self
  have place : s.pc = p.codeBase + BitVec.ofNat 64 slot.1 := by
    change s.pc = p.codeBase + 0#64
    rwa [BitVec.add_zero]
  have zero : (0 : BitVec 12).signExtend 64 = 0#64 := by decide +kernel
  have grant : ReadGrant memory (seeded m s 2) (s.reg 10#5 + (0 : BitVec 12).signExtend 64) Width.double.bytes := by
    rw [zero, BitVec.add_zero]
    exact readGrant
  have load := loadRun m s memory regs ram .double 10#5 12 0 slot.2.2 2
    (.inr ⟨rfl, fun _ => rfl⟩) grant
  rw [zero, BitVec.add_zero] at load
  obtain ⟨path, agree, mapped, unchanged, system⟩ := load
  have executed := singleRetirement path
  have fetched := Retirement.reviewed member image ram regs place halfAligned profile bare fetchGrant executed
  change Retirement p.codeBase (fetchAccesses s.pc (.compressed 0x6110#16) ++
    [⟨.read, s.reg 10#5 + 0#64, 8⟩]) m _ at fetched
  rw [BitVec.add_zero] at fetched
  exact ⟨fetched, agree, mapped, unchanged, system⟩

theorem countFetched {p : Placement} {memory : Memory} {m : RegisterMachine} {s : CPU}
    (image : placedImage p memory) (ram : RAMAgrees memory m)
    (regs : RegistersAgree m s) (pc : s.pc = p.codeBase + 2#64)
    (halfAligned : Sail.BitVec.access s.pc 0 = 0#1)
    (profile : Profile m) (bare : BareMachine m)
    (fetchGrant : FetchGrants memory m s.pc)
    (readGrant : ReadGrant memory (seeded m s 2) (s.reg 10#5 + 8#64) 8) :
    let value := memory.read64 (s.reg 10#5 + 8#64)
    let t := afterWrite m s 2 13 value
    Retirement p.codeBase (fetchAccesses s.pc (.compressed 0x6514#16) ++
      [⟨.read, s.reg 10#5 + 8#64, 8⟩]) m t ∧
      RegistersAgree t (afterWriteView s 2 13 value) ∧ RAMAgrees memory t ∧
      t.mem = m.mem ∧ SystemRegistersAgree m t := by
  let slot : ReviewedSite := (2, .compressed 0x6514#16, .C_LD (1, .Cregidx 2, .Cregidx 5))
  have member : slot ∈ reviewedSites := List.mem_cons_of_mem _ List.mem_cons_self
  have place : s.pc = p.codeBase + BitVec.ofNat 64 slot.1 := pc
  have eight : (8 : BitVec 12).signExtend 64 = 8#64 := by decide +kernel
  have grant : ReadGrant memory (seeded m s 2) (s.reg 10#5 + (8 : BitVec 12).signExtend 64) Width.double.bytes := by
    rw [eight]
    exact readGrant
  have load := loadRun m s memory regs ram .double 10#5 13 8 slot.2.2 2
    (.inr ⟨rfl, fun _ => rfl⟩) grant
  rw [eight] at load
  obtain ⟨path, agree, mapped, unchanged, system⟩ := load
  have executed := singleRetirement path
  have fetched := Retirement.reviewed member image ram regs place halfAligned profile bare fetchGrant executed
  change Retirement p.codeBase (fetchAccesses s.pc (.compressed 0x6514#16) ++
    [⟨.read, s.reg 10#5 + 8#64, 8⟩]) m _ at fetched
  exact ⟨fetched, agree, mapped, unchanged, system⟩

theorem immediateFetched {p : Placement} {memory : Memory} {m : RegisterMachine} {s : CPU}
    {offset : Nat} {word : BitVec 16} {imm : BitVec 6} {dst : Reg}
    (reviewed : (offset, .compressed word, .C_LI (imm, .Regidx dst)) ∈ reviewedSites)
    (image : placedImage p memory) (ram : RAMAgrees memory m)
    (regs : RegistersAgree m s) (pc : s.pc = p.codeBase + BitVec.ofNat 64 offset)
    (halfAligned : Sail.BitVec.access s.pc 0 = 0#1)
    (profile : Profile m) (bare : BareMachine m) (grant : FetchGrants memory m s.pc) :
    let value := (imm.signExtend 12).signExtend 64
    let t := afterWrite m s 2 dst value
    Retirement p.codeBase (fetchAccesses s.pc (.compressed word)) m t ∧
      RegistersAgree t (afterWriteView s 2 dst value) ∧ RAMAgrees memory t ∧
      t.mem = m.mem ∧ SystemRegistersAgree m t := by
  have retired := Retirement.reviewed reviewed image ram regs pc halfAligned profile bare grant
    (retireLoadImmediate m s regs dst imm)
  change Retirement p.codeBase (fetchAccesses s.pc (.compressed word) ++ []) m _ at retired
  rw [List.append_nil] at retired
  let value := (imm.signExtend 12).signExtend 64
  have mem := afterWrite_mem m s 2 dst value
  have ram' : RAMAgrees memory (afterWrite m s 2 dst value) := by
    intro a h
    rw [mem]
    exact ram a h
  exact ⟨retired, afterWrite_agrees regs 2 dst value, ram', mem, afterWrite_system m s 2 dst value⟩

private theorem Profile.preserved {m t : RegisterMachine} (profile : Profile m)
    (env : SystemRegistersAgree m t) : Profile t :=
  ⟨(env .misa (by unfold IsSystemRegister; decide +kernel)).trans profile.misa,
   (env .cur_privilege (by unfold IsSystemRegister; decide +kernel)).trans profile.privilege,
   (env .mseccfg (by unfold IsSystemRegister; decide +kernel)).trans profile.security⟩

private theorem BareMachine.preserved {m t : RegisterMachine} (profile : BareMachine m)
    (env : SystemRegistersAgree m t) : BareMachine t := by
  refine ⟨(env .cur_privilege (by unfold IsSystemRegister; decide +kernel)).trans profile.privilege, ?_⟩
  obtain ⟨state, h, mask⟩ := profile.status
  exact ⟨state, (env .mstatus (by unfold IsSystemRegister; decide +kernel)).trans h, mask⟩

end Snappy.ReadLength.RISCV64

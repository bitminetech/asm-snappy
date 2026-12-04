import SnappyProofs.ReadLength.RISCV64FetchedPrefix
import SnappyProofs.ReadLength.RISCV64Invocation
import SnappyProofs.ReadLength.RISCV64ABI

noncomputable section

namespace Snappy.ReadLength.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 SnappyProofs.RISCV64Scalar

/-- Before output publication, the platform gives the executable mapping
and ordinary instruction-fetch protections for live reviewed sites. -/
def ReadOnlyFetchGrants (s : CallState) : Prop :=
  ∀ m, m.mem = s.machine.mem → SystemRegistersAgree s.machine m →
    ∀ offset < 74, FetchGrants s.memory m (s.call.codeBase + BitVec.ofNat 64 offset)

theorem profileAt {s : CallState} (entry : Entry s) {m : RegisterMachine}
    (env : SystemRegistersAgree s.machine m) : Profile m :=
  ⟨(env .misa (by unfold IsSystemRegister; decide +kernel)).trans entry.isa,
   (env .cur_privilege (by unfold IsSystemRegister; decide +kernel)).trans entry.machineProfile.privilege,
   (env .mseccfg (by unfold IsSystemRegister; decide +kernel)).trans entry.mseccfg⟩

theorem bareAt {s : CallState} (entry : Entry s) {m : RegisterMachine}
    (env : SystemRegistersAgree s.machine m) : BareMachine m := by
  obtain ⟨ms, known, mask⟩ := entry.machineProfile.status
  exact ⟨(profileAt entry env).privilege, ms,
    (env .mstatus (by unfold IsSystemRegister; decide +kernel)).trans known, mask⟩

private theorem supplyFetch {s : CallState} (policy : ReadOnlyFetchGrants s) {m : RegisterMachine}
    {v : CPU} {offset : Nat} (pc : v.pc = s.call.codeBase + BitVec.ofNat 64 offset)
    (fits : offset < 74) (mem : m.mem = s.machine.mem) (env : SystemRegistersAgree s.machine m) :
    FetchGrants s.memory m v.pc := by
  rw [pc]
  exact policy m mem env offset fits

theorem evenAt {s : CallState} (entry : Entry s) {v : CPU} {offset : Nat}
    (pc : v.pc = s.call.codeBase + BitVec.ofNat 64 offset)
    (even : (BitVec.ofNat 64 offset).toNat % 2 = 0) : pcEven v.pc :=
  pc.symm ▸ pcEven_offset entry.codeAlign even

theorem retireReadOnly {s : CallState} (entry : Entry s) (policy : ReadOnlyFetchGrants s)
    {m t : RegisterMachine} {v : CPU} {reviewed : ReviewedSite}
    (known : reviewed ∈ reviewedSites)
    (regs : RegistersAgree m v) (pc : v.pc = s.call.codeBase + BitVec.ofNat 64 reviewed.1)
    (mem : m.mem = s.machine.mem) (env : SystemRegistersAgree s.machine m)
    (even : (BitVec.ofNat 64 reviewed.1).toNat % 2 = 0)
    (ran : (retireScalar reviewed.2.1.width reviewed.2.2).run m = .ok true t) :
    Retirement s.call.codeBase
      (site s.call.codeBase reviewed.1 reviewed.2.1.width (dataAccesses v reviewed.2.2)) m t := by
  have ram : RAMAgrees s.memory m := by
    intro a h
    rw [mem]
    exact entry.ram a h
  have bounded : reviewed.1 < 74 := by
    have fits := siteFits _ (reviewedEncoding known)
    have positive : 0 < reviewed.2.1.width := by
      cases reviewed.2.1 <;> simp [Encoding.width]
    change reviewed.1 + reviewed.2.1.width ≤ 74 at fits
    omega
  have observe := Retirement.reviewed known entry.protection ram regs pc (evenAt entry pc even)
    (profileAt entry env) (bareAt entry env) (supplyFetch policy pc bounded mem env) ran
  rw [fetchAccesses_schedule, pc] at observe
  exact observe

private theorem reviewedInit14 : (4, .compressed 0x4701#16, .C_LI (0, .Regidx 14)) ∈ reviewedSites :=
  List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)

private theorem reviewedInit15 : (6, .compressed 0x4781#16, .C_LI (0, .Regidx 15)) ∈ reviewedSites :=
  List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))

private theorem reviewedInit16 : (8, .compressed 0x4801#16, .C_LI (0, .Regidx 16)) ∈ reviewedSites :=
  List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))

set_option maxHeartbeats 5000000 in
/-- Five real fetches retire the complete callable prologue. Both
descriptor words are resolved from the caller's loaded pointer. -/
theorem prologueFetched (s : CallState) (entry : Entry s) (data : AccessGrants s)
    (policy : ReadOnlyFetchGrants s) :
    ∃ t v, FetchedPath s.call.codeBase (prologue s.call.codeBase s.call.descriptor.base) s.machine t ∧
      RegistersAgree t v ∧ RAMAgrees s.memory t ∧ t.mem = s.machine.mem ∧ SystemRegistersAgree s.machine t ∧
      v.pc = s.call.codeBase + 10#64 ∧ v.reg 12#5 = s.call.input.base ∧
      (v.reg 13#5).toNat = s.call.bytes.length ∧
      v.reg 14#5 = 0 ∧ v.reg 15#5 = 0 ∧ v.reg 16#5 = 0 ∧
      v.reg 11#5 = s.call.output.base ∧ v.reg 1#5 = s.view.reg 1#5 ∧ RegisterFrame s.view v := by
  let pointer := s.memory.read64 (s.view.reg 10#5)
  let a := afterWrite s.machine s.view 2 12 pointer
  let av := afterWriteView s.view 2 12 pointer
  have initial : SystemRegistersAgree s.machine s.machine := fun _ _ => rfl
  have here : s.view.pc = s.call.codeBase + BitVec.ofNat 64 0 := by
    simpa [BitVec.add_zero] using entry.pc
  obtain ⟨first, ar, aRAM, aMem, aEnv⟩ :=
    pointerFetched entry.protection entry.ram entry.registers entry.pc (evenAt entry here (by decide))
      (profileAt entry initial) entry.machineProfile (supplyFetch policy here (by decide) rfl initial) data.start
  change RegistersAgree a av at ar
  have ap : av.pc = s.call.codeBase + 2#64 := by change s.view.pc + 2#64 = _; rw [entry.pc]
  have aReg : av.reg 10#5 = s.view.reg 10#5 := rfl
  have countGrant : ReadGrant s.memory (seeded a av 2) (av.reg 10#5 + 8#64) 8 := by rw [aReg]; exact data.count
  obtain ⟨second, br, bRAM, bm, be⟩ :=
    countFetched entry.protection aRAM ar ap (evenAt entry ap (by decide))
      (profileAt entry aEnv) (bareAt entry aEnv) (supplyFetch policy ap (by decide) aMem aEnv) countGrant
  let count := s.memory.read64 (av.reg 10#5 + 8#64)
  let b := afterWrite a av 2 13 count
  let bv := afterWriteView av 2 13 count
  change RegistersAgree b bv at br
  have bMem := bm.trans aMem
  have bEnv := aEnv.trans be
  have bp : bv.pc = s.call.codeBase + 4#64 := by
    change av.pc + 2#64 = _
    rw [ap, BitVec.add_assoc]
    rfl
  have zero : ((0 : BitVec 6).signExtend 12).signExtend 64 = 0 := by decide +kernel
  have init14 := immediateFetched reviewedInit14 entry.protection bRAM br bp (evenAt entry bp (by decide))
    (profileAt entry bEnv) (bareAt entry bEnv) (supplyFetch policy bp (by decide) bMem bEnv)
  rw [zero] at init14
  obtain ⟨third, cr, cRAM, cm, ce⟩ := init14
  let c := afterWrite b bv 2 14 0
  let cv := afterWriteView bv 2 14 0
  change RegistersAgree c cv at cr
  have cMem := cm.trans bMem
  have cEnv := bEnv.trans ce
  have cp : cv.pc = s.call.codeBase + 6#64 := by
    change bv.pc + 2#64 = _
    rw [bp, BitVec.add_assoc]
    rfl
  have init15 := immediateFetched reviewedInit15 entry.protection cRAM cr cp (evenAt entry cp (by decide))
    (profileAt entry cEnv) (bareAt entry cEnv) (supplyFetch policy cp (by decide) cMem cEnv)
  rw [zero] at init15
  obtain ⟨fourth, dr, dRAM, dm, de⟩ := init15
  let d := afterWrite c cv 2 15 0
  let dv := afterWriteView cv 2 15 0
  change RegistersAgree d dv at dr
  have dMem := dm.trans cMem
  have dEnv := cEnv.trans de
  have dp : dv.pc = s.call.codeBase + 8#64 := by
    change cv.pc + 2#64 = _
    rw [cp, BitVec.add_assoc]
    rfl
  have init16 := immediateFetched reviewedInit16 entry.protection dRAM dr dp (evenAt entry dp (by decide))
    (profileAt entry dEnv) (bareAt entry dEnv) (supplyFetch policy dp (by decide) dMem dEnv)
  rw [zero] at init16
  obtain ⟨fifth, er, eRAM, em, ee⟩ := init16
  let e := afterWrite d dv 2 16 0
  let ev := afterWriteView dv 2 16 0
  have newPC : ev.pc = s.call.codeBase + 10#64 := by
    change dv.pc + 2#64 = _
    rw [dp, BitVec.add_assoc]
    rfl
  have p12 : ev.reg 12#5 = s.call.input.base := by
    change pointer = _
    unfold pointer
    rw [entry.descriptor, entry.input]
  have p13 : (ev.reg 13#5).toNat = s.call.bytes.length := by
    change count.toNat = _
    unfold count
    rw [aReg, entry.descriptor]
    exact entry.count
  have event0 : fetchAccesses s.view.pc (.compressed 0x6110#16) ++ [⟨.read, s.view.reg 10#5, 8⟩] =
      site s.call.codeBase 0 2 [⟨.read, s.call.descriptor.base, 8⟩] := by
    rw [fetchAccesses_schedule, here, entry.descriptor]
    rfl
  have event1 : fetchAccesses av.pc (.compressed 0x6514#16) ++ [⟨.read, av.reg 10#5 + 8#64, 8⟩] =
      site s.call.codeBase 2 2 [⟨.read, s.call.descriptor.base + 8#64, 8⟩] := by
    rw [fetchAccesses_schedule, ap, aReg, entry.descriptor]
    rfl
  have first' : Retirement s.call.codeBase
      (site s.call.codeBase 0 2 [⟨.read, s.call.descriptor.base, 8⟩]) s.machine a := event0 ▸ first
  have second' : Retirement s.call.codeBase
      (site s.call.codeBase 2 2 [⟨.read, s.call.descriptor.base + 8#64, 8⟩]) a b := event1 ▸ second
  rw [fetchAccesses_schedule, bp] at third
  rw [fetchAccesses_schedule, cp] at fourth
  rw [fetchAccesses_schedule, dp] at fifth
  have aFrame : RegisterFrame s.view av :=
    (RegisterFrame.refl s.view).write 2 12 pointer (by unfold PreservedRegister; decide +kernel)
  have bFrame : RegisterFrame s.view bv := aFrame.write 2 13 count (by unfold PreservedRegister; decide +kernel)
  have cFrame : RegisterFrame s.view cv := bFrame.write 2 14 0 (by unfold PreservedRegister; decide +kernel)
  have dFrame : RegisterFrame s.view dv := cFrame.write 2 15 0 (by unfold PreservedRegister; decide +kernel)
  have eFrame : RegisterFrame s.view ev := dFrame.write 2 16 0 (by unfold PreservedRegister; decide +kernel)
  refine ⟨e, ev, ?_, er, eRAM, em.trans dMem, dEnv.trans ee, newPC, p12, p13, rfl, rfl, rfl,
    entry.output, rfl, eFrame⟩
  simp only [Encoding.width] at third fourth fifth
  simp only [prologue, site, List.append_nil]
  exact .step first' (.step second' (.step third (.step fourth (.step fifth (.refl _ _)))))


end Snappy.ReadLength.RISCV64

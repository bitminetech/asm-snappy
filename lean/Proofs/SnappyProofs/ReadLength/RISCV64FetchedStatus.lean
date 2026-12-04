import SnappyProofs.ReadLength.RISCV64WritableFetch

noncomputable section

namespace Snappy.ReadLength.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 SnappyProofs.RISCV64Scalar

set_option maxHeartbeats 9000000

theorem statusFetched {call : CallState} (entry : Entry call) (policy : WritableFetchGrants call)
    {memory : Memory} {m : RegisterMachine} {s : CPU} {offset : Nat}
    (here : LoadedCursor call memory m s offset) (status : BitVec 6)
    {statusWord returnWord : BitVec 16}
    (setStatus : (offset, .compressed statusWord, .C_LI (status, .Regidx 10)) ∈ reviewedSites)
    (returnSlot : (offset + 2, .compressed returnWord, .C_JR (.Regidx 1)) ∈ reviewedSites)
    (statusEven : (BitVec.ofNat 64 offset).toNat % 2 = 0)
    (returnEven : (BitVec.ofNat 64 (offset + 2)).toNat % 2 = 0)
    (aligned : (s.reg 1#5).toNat % 2 = 0) :
    ∃ t v, FetchedPath call.call.codeBase
      [site call.call.codeBase offset 2, site call.call.codeBase (offset + 2) 2] m t ∧
      RegistersAgree t v ∧ t.mem = m.mem ∧ SystemRegistersAgree call.machine t ∧
      v.pc = s.reg 1#5 ∧ v.reg 10#5 = (status.signExtend 12).signExtend 64 ∧
      RegisterFrame call.view v := by
  let value := (status.signExtend 12).signExtend 64
  let a := afterWrite m s 2 10#5 value
  let av := afterWriteView s 2 10#5 value
  have first := loadedRetirement entry policy setStatus here statusEven
    (retireLoadImmediate m s here.registers 10 status)
  have env := here.environment.trans (afterWrite_system m s 2 10#5 value)
  have mem := afterWrite_mem m s 2 10#5 value
  have frame := here.frame.write 2 10#5 value (by unfold PreservedRegister; decide +kernel)
  have aReady : LoadedCursor call memory a av (offset + 2) := by
    refine ⟨afterWrite_agrees here.registers 2 10#5 value, ?_, here.image, here.cells, ?_, env, frame⟩
    · change s.pc + BitVec.ofNat 64 2 = _
      rw [here.pc, BitVec.ofNat_add, BitVec.add_assoc]
    · intro a h
      rw [mem]
      exact here.ram a h
  have profile := profileAt entry env
  have safeReturn : (av.reg 1#5).toNat % 2 = 0 := aligned
  have toCaller : returnTarget av = s.reg 1#5 := returnTarget_eq av safeReturn
  have returned := returnRun aReady.registers profile.misa profile.privilege profile.security
  rw [toCaller] at returned
  obtain ⟨next, ran, endPath⟩ := returned
  let t := afterJump a av (s.reg 1#5)
  let v : CPU := { av with pc := s.reg 1#5 }
  have single := (show next = t from endPath) ▸ ran
  have second := loadedRetirement entry policy returnSlot aReady returnEven single
  have untouched := afterJump_keeps a av (s.reg 1#5)
  exact ⟨t, v, .step first (.step second (.refl _ _)), afterJump_agrees aReady.registers _,
    untouched.1.trans mem, env.trans untouched.2, rfl, rfl, frame⟩

end Snappy.ReadLength.RISCV64

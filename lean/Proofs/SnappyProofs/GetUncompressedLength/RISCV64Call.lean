import SnappyProofs.RISCV64Scalar

noncomputable section

namespace Snappy.GetUncompressedLength.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 SnappyProofs.RISCV64Scalar

private theorem runLink (m : RegisterMachine) (s : CPU) (view : RegistersAgree m s)
    (offset : BitVec 21) (link misa : Addr) (next : m.regs.get? .nextPC = some link)
    (placed : Sail.BitVec.access (s.pc + offset.signExtend 64) 0 = 0#1)
    (mode : m.regs.get? .misa = some misa) (compressed : _get_Misa_C misa = 1#1) :
    (execute_JAL offset (.Regidx 1)).run m = .ok (.Retire_Success ())
      (writeGpr (setNextPC m (s.pc + offset.signExtend 64)) 1 link) := by
  have jump := run_jump_to m _ misa placed mode compressed
  have ret : (get_next_pc ()).run m = .ok link m := run_readRegister _ .nextPC _ next
  have pc := run_readRegister m .PC s.pc view.pc
  have extendOffset : sign_extend (m := 64) offset = offset.signExtend 64 := by
    simp [sign_extend, Sail.BitVec.signExtend]
  unfold execute_JAL
  rw [run_bind_ok _ _ _ _ _ ret, run_bind_ok _ _ _ _ _ pc, extendOffset, run_bind_ok _ _ _ _ _ jump]
  rw [run_bind_ok _ _ _ _ _ (run_writeGpr _ 1 link)]
  rfl

/-- Sail's linked JAL sets the callee PC and stores the next wrapper PC in RA. -/
theorem retireLinkedCall (m : RegisterMachine) (s : CPU) (view : RegistersAgree m s)
    (offset : BitVec 21) (misa : Addr) (mode : m.regs.get? .misa = some misa)
    (compressed : _get_Misa_C misa = 1#1) (placed : Sail.BitVec.access (s.pc + offset.signExtend 64) 0 = 0#1) :
    let target := s.pc + offset.signExtend 64
    let link := (s.advance 4).pc
    RegisterRetires m 4 (.JAL (offset, .Regidx 1)) {s.put 1 link with pc := target} := by
  let link := (s.advance 4).pc
  let target := s.pc + offset.signExtend 64
  let seeded := setNextPC m link
  let jumped := setNextPC seeded target
  let changed := writeGpr jumped 1 link
  have stable := SystemRegistersAgree.setNextPC m link
  have selected : seeded.regs.get? .misa = some misa :=
    (stable .misa (by unfold IsSystemRegister; decide +kernel)).trans mode
  have action : (executeSupported (.JAL (offset, .Regidx 1))).run seeded = .ok (.Retire_Success ()) changed :=
    runLink seeded s (view.next link) offset link misa (lookup_setNextPC m link) placed selected compressed
  have next : changed.regs.get? .nextPC = some target := by
    rw [lookup_writeGpr_nextPC]
    exact lookup_setNextPC seeded target
  have state := (((view.next link).next target).put 1 link).setPC target
  have environment := stable.trans ((SystemRegistersAgree.setNextPC seeded target).trans
    ((SystemRegistersAgree.writeGpr jumped 1 link).trans (SystemRegistersAgree.setPC changed target)))
  exact ⟨setPC changed target, run_retireScalar m changed s view 4 _ target action next, state, rfl, environment⟩

end Snappy.GetUncompressedLength.RISCV64

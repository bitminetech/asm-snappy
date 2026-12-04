import SnappyProofs.UncompressBlock.RISCV64WideStep

noncomputable section

namespace Snappy.UncompressBlock.RISCV64

open LeanRV64D LeanRV64D.Functions SnappyProofs.RISCV64Scalar
open Snappy.ReadLength.RISCV64 (Event)

theorem replay_wide_finish {call : Invocation} {current : View} {consumed : Nat} {produced : ByteArray}
    (entry : Entry call) (p : Position call current consumed produced)
    (pc : current.registers.pc = addressAt call.place.code 86) :
    ∃ next trace, trace.length = 1 ∧ trace = [scheduled call.place.code 86] ∧ ScopedPath call.place trace current.machine next.machine ∧
      Position call next consumed produced ∧ next.registers.pc = addressAt call.place.code 88 ∧
      next.registers.reg 6 = current.registers.reg 6 + 1 := by
  let next := writeView current 2 6 (current.registers.reg 6 + 1)
  have added := replay_addi_compressed 6 1 (offset := 86) ⟨rfl, rfl, rfl, rfl⟩ entry p.machine pc
  have live : Live call next := added.2
  refine ⟨next, _, rfl, congrArg (· :: []) (scheduled_at (data := []) pc rfl), added.1, ?_, ?_, writeView_dest _ _ _ _ (by decide)⟩
  · apply p.same live rfl
    intro r keep
    change next.registers.reg r = _
    apply writeView_other
    intro same
    subst r
    exact (by decide : ¬_) keep
  · rw [writeView_pc, pc]
    exact address_add _ 86 2

end Snappy.UncompressBlock.RISCV64

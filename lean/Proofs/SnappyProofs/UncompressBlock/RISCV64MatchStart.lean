import SnappyProofs.UncompressBlock.RISCV64Match
import SnappyProofs.UncompressBlock.RISCV64LiteralDispatch

noncomputable section

namespace Snappy.UncompressBlock.RISCV64

open LeanRV64D LeanRV64D.Functions SnappyProofs.RISCV64Scalar
open Snappy.ReadLength.RISCV64 (Event afterBranch afterBranchView)

theorem replay_match_source {call : Invocation} {current : View} {consumed offset : Nat} {produced : ByteArray}
    (entry : Entry call) (p : Position call current consumed produced)
    (pc : current.registers.pc = addressAt call.place.code 264)
    (offsetWord : current.registers.reg 28 = BitVec.ofNat 64 offset)
    (fits : offset ≤ produced.size) :
    let next := writeView current 4 29 (current.registers.reg 16 - current.registers.reg 28)
    ScopedPath call.place [observed current.registers (exactSite 264)] current.machine next.machine ∧
      Position call next consumed produced ∧ next.registers.pc = addressAt call.place.code 268 ∧
      next.registers.reg 29 = addressAt call.place.output.base (produced.size - offset) ∧
      next.registers.reg 6 = current.registers.reg 6 := by
  let next := writeView current 4 29 (current.registers.reg 16 - current.registers.reg 28)
  have calcSource := replay_binary 29 16 28 .SUB (offset := 264) ⟨rfl, rfl, rfl, rfl⟩ entry p.machine pc
  have live : Live call next := calcSource.2
  have word : offset < 2 ^ 64 := by
    have := p.outputBound
    have := entry.outputEnd
    omega
  refine ⟨calcSource.1, ?_, ?_, ?_, writeView_other _ _ _ _ _ (by decide)⟩
  · apply p.same live rfl
    intro r keep
    change next.registers.reg r = _
    apply writeView_other
    intro scratch
    subst r
    exact (by decide : ¬_) keep
  · change next.registers.pc = _
    rw [writeView_pc, pc]
    exact address_add _ 264 4
  · change next.registers.reg 29 = _
    rw [writeView_dest _ _ _ _ (by decide), p.output, offsetWord]
    change call.place.output.base + BitVec.ofNat 64 produced.size - BitVec.ofNat 64 offset = _
    have assoc : call.place.output.base + BitVec.ofNat 64 produced.size - BitVec.ofNat 64 offset =
        call.place.output.base + (BitVec.ofNat 64 produced.size - BitVec.ofNat 64 offset) := by bv_omega
    rw [assoc, BitVec.ofNat_sub_ofNat_of_le _ _ word fits]
    rfl

end Snappy.UncompressBlock.RISCV64

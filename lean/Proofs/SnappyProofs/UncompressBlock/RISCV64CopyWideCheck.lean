import SnappyProofs.UncompressBlock.RISCV64CopyWideDispatch

noncomputable section

namespace Snappy.UncompressBlock.RISCV64

open LeanRV64D LeanRV64D.Functions SnappyProofs.RISCV64Scalar
open Snappy.ReadLength.RISCV64 (Event afterBranch afterBranchView)

inductive CopyWidth where
  | two
  | four

def CopyWidth.bytes : CopyWidth → Nat
  | .two => 2
  | .four => 4

def CopyWidth.guard : CopyWidth → Nat
  | .two => 180
  | .four => 204

def CopyWidth.reject (w : CopyWidth) : BitVec 13 :=
  BitVec.ofNat 13 (298 - w.guard)

private theorem checkEncoding (width : CopyWidth) :
    AtEncoding width.guard 4 (.BTYPE (width.reject, .Regidx 7, .Regidx 29, .BLTU)) := by
  cases width <;> exact ⟨rfl, rfl, rfl, rfl⟩

theorem replay_copy_wide_marker {call : Invocation} {current : View} {consumed : Nat} {produced : ByteArray}
    (entry : Entry call) (p : Position call current consumed produced)
    (pc : current.registers.pc = addressAt call.place.code 202) :
    let next := writeView current 2 7 4
    ScopedPath call.place [observed current.registers (exactSite 202)] current.machine next.machine ∧
      Position call next consumed produced ∧ next.registers.pc = addressAt call.place.code 204 ∧
      next.registers.reg 7 = 4 ∧ next.registers.reg 6 = current.registers.reg 6 ∧
      next.registers.reg 29 = current.registers.reg 29 := by
  let next := writeView current 2 7 4
  have marked := replay_li_compressed 7 4 (offset := 202) ⟨rfl, rfl, rfl, rfl⟩ entry p.machine pc
  have live : Live call next := marked.2
  refine ⟨marked.1, ?_, ?_, writeView_dest current 2 7 4 (by decide),
    writeView_other current 2 7 4 6 (by decide), writeView_other current 2 7 4 29 (by decide)⟩
  · apply p.same live rfl
    intro r keep
    apply writeView_other
    intro same
    subst r
    exact (by decide : ¬_) keep
  · rw [writeView_pc, pc]
    exact address_add _ 202 2

theorem replay_copy_wide_check {call : Invocation} {current : View} {consumed : Nat} {produced : ByteArray}
    (entry : Entry call) (p : Position call current consumed produced) (width : CopyWidth)
    (pc : current.registers.pc = addressAt call.place.code width.guard)
    (request : current.registers.reg 7 = BitVec.ofNat 64 width.bytes)
    (remaining : current.registers.reg 29 = BitVec.ofNat 64 (call.place.source.size - consumed)) :
    ∃ next trace, trace.length = 1 ∧ trace = [scheduled call.place.code width.guard] ∧ ScopedPath call.place trace current.machine next.machine ∧
      Position call next consumed produced ∧ next.registers.reg 6 = current.registers.reg 6 ∧
      (if consumed + width.bytes ≤ call.place.source.size then
        next.registers.pc = addressAt call.place.code (width.guard + 4)
      else AtRefusal call next) := by
  have offset : width.guard + (298 - width.guard) = 298 := by cases width <;> decide
  have disp : width.reject.signExtend 64 = BitVec.ofNat 64 (298 - width.guard) := by
    cases width <;> decide +kernel
  have target : current.registers.pc + width.reject.signExtend 64 = addressAt call.place.code 298 := by
    rw [pc, disp, address_add, offset]
  let reject := branchTaken .BLTU (current.registers.reg 29) (current.registers.reg 7)
  let next : View := ⟨afterBranch current.machine current.registers reject (width.reject.signExtend 64),
    afterBranchView current.registers reject (width.reject.signExtend 64), current.memory⟩
  have branch := replay_branch 29 7 width.reject .BLTU (checkEncoding width) entry p.machine pc
    (evenAt entry target (by decide))
  have life : Live call next := branch.2
  have position : Position call next consumed produced := p.same life rfl (fun _ _ => rfl)
  have widthBound : width.bytes < 2 ^ 64 := by cases width <;> decide
  have remainingBound : call.place.source.size - consumed < 2 ^ 64 := by have := entry.sourceEnd; omega
  have compare : reject = decide (call.place.source.size < consumed + width.bytes) := by
    unfold reject branchTaken
    rw [request, remaining, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt widthBound,
      Nat.mod_eq_of_lt remainingBound]
    by_cases room : consumed + width.bytes ≤ call.place.source.size
    · have ok : ¬ (call.place.source.size - consumed < width.bytes) := by omega
      have inBounds : ¬ (call.place.source.size < consumed + width.bytes) := by omega
      rw [decide_eq_false ok, decide_eq_false inBounds]
    · have over : call.place.source.size - consumed < width.bytes := by have := p.inputBound; omega
      have overflow : call.place.source.size < consumed + width.bytes := by omega
      rw [decide_eq_true over, decide_eq_true overflow]
  refine ⟨next, _, rfl, ?_, branch.1, position, rfl, ?_⟩
  · exact congrArg (· :: []) (scheduled_at (data := []) pc (by rw [(checkEncoding width).exact]; rfl))
  by_cases room : consumed + width.bytes ≤ call.place.source.size
  · rw [ite_eq_left room]
    change (if reject then current.registers.pc + width.reject.signExtend 64 else current.registers.pc + 4#64) = _
    rw [compare, decide_eq_false (Nat.not_lt_of_ge room), pc]
    exact address_add _ width.guard 4
  · rw [ite_eq_right room]
    refine ⟨?_, life, position.abi⟩
    change (if reject then current.registers.pc + width.reject.signExtend 64 else current.registers.pc + 4#64) = _
    rw [compare, decide_eq_true (Nat.lt_of_not_ge room)]
    exact target

end Snappy.UncompressBlock.RISCV64

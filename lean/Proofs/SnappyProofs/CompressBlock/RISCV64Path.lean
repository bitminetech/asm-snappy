import SnappyProofs.CompressBlock.RISCV64Cursor

noncomputable section

namespace Snappy.CompressBlock.RISCV64

open LeanRV64D SnappyProofs.RISCV64Scalar
open Snappy.Compress.RISCV64.Encoder
open Snappy.ReadLength.RISCV64 (Event containsOffset)

set_option maxRecDepth 65536
set_option maxHeartbeats 15000000

private theorem retirement_unique {code : Addr} {m n p : RegisterMachine} {one two : Event}
    (first : Retirement image code one m n) (second : Retirement image code two m p) :
    n = p ∧ one = two := by
  obtain ⟨a, left, foundLeft, leftRegs, leftPC, leftStep, leftTrace⟩ := first
  obtain ⟨b, right, foundRight, rightRegs, rightPC, rightStep, rightTrace⟩ := second
  have pcEq := Option.some.inj (leftRegs.pc.symm.trans rightRegs.pc)
  have firstSize := (site_fits (List.mem_of_find?_eq_some foundLeft)).2
  have secondSize := (site_fits (List.mem_of_find?_eq_some foundRight)).2
  have sameBits := (BitVec.add_right_inj code).mp (leftPC.symm.trans (pcEq.trans rightPC))
  have sameNat := congrArg BitVec.toNat sameBits
  have sameOff : left.offset = right.offset := by
    simpa only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : left.offset < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : right.offset < 2 ^ 64)] using sameNat
  have sameSite : left = right := by
    change siteAt left.offset = some left at foundLeft
    change siteAt right.offset = some right at foundRight
    rw [sameOff] at foundLeft
    exact Option.some.inj (foundLeft.symm.trans foundRight)
  subst right
  have regEq : a.reg = b.reg := funext (fun r => Option.some.inj ((leftRegs.gprs r).symm.trans (rightRegs.gprs r)))
  have states := leftStep.symm.trans rightStep
  have result : n = p := by cases states; rfl
  refine ⟨result, ?_⟩
  rw [leftTrace, rightTrace, pcEq, data, data, regEq]

def ReturnsOutside (code : Addr) (m : RegisterMachine) : Prop :=
  ∃ pc, m.regs.get? .PC = some pc ∧ ¬(image.region code).contains pc 1

private theorem retirement_inside {code : Addr} {m after : RegisterMachine} {event : Event}
    (valid : (image.region code).valid) (step : Retirement image code event m after) : ¬ReturnsOutside code m := by
  intro returned
  obtain ⟨pc, register, outside⟩ := returned
  obtain ⟨view, site, member, live, whereAt, _, _⟩ := step
  have eq := Option.some.inj (register.symm.trans live.pc)
  have size := (site_fits (List.mem_of_find?_eq_some member)).2
  apply outside
  rw [eq, whereAt]
  exact containsOffset valid (by change site.offset + 1 ≤ 1058; omega) (by decide)

/-- Two completed fetched paths from the same native invocation have
identical trace and endpoint. No instruction can be retired after the
return leaves the executable extent. -/
theorem completedPathUnique {code : Addr} (valid : (image.region code).valid)
    {m n p : RegisterMachine} {first second : List Event}
    (a : Path image code first m n) (b : Path image code second m p)
    (leftDone : ReturnsOutside code n) (rightDone : ReturnsOutside code p) :
    first = second ∧ n = p := by
  induction a generalizing p second with
  | done m =>
    cases b with
    | done => exact ⟨rfl, rfl⟩
    | next head _ => exact (retirement_inside valid head leftDone).elim
  | next here firstRest ih =>
    cases b with
    | done => exact (retirement_inside valid here rightDone).elim
    | next there otherRest =>
      obtain ⟨state, same⟩ := retirement_unique here there
      cases state
      obtain ⟨tails, completed⟩ := ih otherRest leftDone rightDone
      rw [same, tails]
      exact ⟨rfl, completed⟩

theorem Cursor.completedScope {start : Call} (entry : Entry image start) (after : Cursor start)
    {trace : List Event} (complete : Path image start.code trace start.machine after.machine)
    (returned : after.cpu.pc = start.view.reg 1) :
    ∀ event ∈ trace, ∀ access ∈ event, Within image start access := by
  obtain ⟨other, ran, bounded⟩ := after.history
  have stopped : ReturnsOutside start.code after.machine :=
    ⟨_, after.registers.pc, returned.symm ▸ entry.linkOutside⟩
  have same := (completedPathUnique (entry.regions (image.region start.code) (by simp))
    complete ran stopped stopped).1
  simpa only [same] using bounded

end Snappy.CompressBlock.RISCV64

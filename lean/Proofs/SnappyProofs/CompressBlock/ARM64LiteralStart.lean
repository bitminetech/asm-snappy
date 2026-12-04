import SnappyProofs.CompressBlock.ARM64LiteralSites

namespace Snappy.CompressBlock.ARM64
open Arm64

private def countLiteral : Instr := .addSubShift .W64 .SUB .x16 .x10 .x9 .LSL 0
private def previousLength : Instr := .addSubImm .W64 .SUB .x16 .x16 1 false
private def cmpWidth : Instr := .addSubImm .W64 .SUBS .xzr .x16 60 false
private def branchLong : Instr := .bCond .CS 16

private theorem sub_result (a b : Addr) : (evalAddSub .W64 .SUB a b none).1 = a - b := by
  apply BitVec.eq_of_toNat_eq
  change ((1#65 + ((~~~b).setWidth 65 + a.setWidth 65)).setWidth 64).toNat = _
  simp only [BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_not]
  have ha := a.isLt
  have hb := b.isLt
  change ((1 + (((2 ^ 64 - 1 - b.toNat) % 2 ^ 65 + a.toNat % 2 ^ 65) %
    2 ^ 65)) % 2 ^ 65) % 2 ^ 64 = (2 ^ 64 - b.toNat + a.toNat) % 2 ^ 64
  omega

/-- Each linked literal macro starts with the same exact count-minus-one
calculation on its source positions. -/
theorem literal_start (site : LiteralSite) {base : Addr} {s : State} (loaded : HasImage base s.mem)
    (running : s.status = .Running) (pc : s.pc = site.pc base 0) :
    ∃ st, CountedEmitSteps base s st 2 ∧ st.pc = site.pc base 2 ∧ st.mem = s.mem ∧
      st.status = .Running ∧
      st.readReg64 .x16 = s.readReg64 .x10 - s.readReg64 .x9 - 1 ∧
      st.readReg64 .x3 = s.readReg64 .x3 ∧ st.readReg64 .x5 = s.readReg64 .x5 ∧
      st.readReg64 .x9 = s.readReg64 .x9 ∧ st.readReg64 .x10 = s.readReg64 .x10 := by
  let count := s.readReg64 .x10 - s.readReg64 .x9
  let computed := (s.writeReg64 .x16 count).advancePC
  have first := literal_site_step (site := site) (i := ⟨0, by decide⟩)
    (inst := countLiteral) loaded running pc (by decide +kernel)
  have evalFirst : (program base).evalInst countLiteral s = computed := by
    change (s.writeReg64 .x16 (evalAddSub .W64 .SUB (s.readReg64 .x10)
      (s.readReg64 .x9 <<< 0) none).1).advancePC = _
    rw [BitVec.shiftLeft_zero, sub_result]
  rw [evalFirst] at first
  have firstPC : computed.pc = site.pc base 1 := by
    change s.pc + 4#64 = _
    rw [pc]
    exact site.move_pc base (by decide +kernel)
  let finish := (computed.writeReg64 .x16 (count - 1)).advancePC
  have second := literal_site_step (s := computed) (site := site) (i := ⟨1, by decide⟩)
    (inst := previousLength) loaded running firstPC (by decide +kernel)
  have evalSecond : (program base).evalInst previousLength computed = finish := by
    change (computed.writeReg64 .x16 (evalAddSub .W64 .SUB count 1 none).1).advancePC = _
    rw [sub_result]
  rw [evalSecond] at second
  have donePC : finish.pc = site.pc base 2 := by
    change computed.pc + 4#64 = _
    rw [firstPC]
    exact site.move_pc base (by decide +kernel)
  exact ⟨finish, .step first (.step second (.refl _)), donePC, rfl, running, rfl, rfl, rfl, rfl, rfl⟩

/-- The first literal length test branches to the long header exactly
when count minus one is at least sixty. -/
theorem literal_width_guard (site : LiteralSite) {base : Addr} {s : State} (loaded : HasImage base s.mem)
    (running : s.status = .Running) (pc : s.pc = site.pc base 2) :
    ∃ st, CountedEmitSteps base s st 2 ∧ st.mem = s.mem ∧ st.regs = s.regs ∧ st.status = .Running ∧
      st.pc = (if 60 ≤ (s.readReg64 .x16).toNat then site.pc base 7 else site.pc base 4) := by
  let flags := (evalAddSub .W64 .SUBS (s.readReg64 .x16) 60#64 none).2.get!
  let compared := (s.setPState flags).advancePC
  have compare : EmitStep base s compared :=
    literal_site_step (site := site) (i := ⟨2, by decide⟩)
      (inst := cmpWidth) loaded running pc (by decide +kernel)
  have comparedPC : compared.pc = site.pc base 3 := by
    change s.pc + 4#64 = _
    rw [pc]
    exact site.move_pc base (by decide +kernel)
  have carry : flags.c = decide (60 ≤ (s.readReg64 .x16).toNat) :=
    Snappy.ReadLength.ARM64.compare_carry _ 60#64
  let finish := compared.setPC (if 60 ≤ (s.readReg64 .x16).toNat then site.pc base 7 else site.pc base 4)
  have branch := literal_site_step (s := compared) (site := site) (i := ⟨3, by decide⟩)
    (inst := branchLong) loaded running comparedPC (by decide +kernel)
  have branchEval : (program base).evalInst branchLong compared = finish := by
    change (if flags.c then compared.setPC (compared.pc + 16#64) else compared.advancePC) = _
    have fallthrough : compared.advancePC = compared.setPC (site.pc base 4) := by
      change compared.setPC (compared.pc + 4#64) = _
      rw [comparedPC, site.move_pc base (startIndex := 3) (endIndex := 4) (by decide +kernel)]
    rw [carry, fallthrough, comparedPC, site.move_pc base (startIndex := 3) (endIndex := 7) (by decide +kernel)]
    simp [finish]
    split <;> rfl
  rw [branchEval] at branch
  exact ⟨finish, .step compare (.step branch (.refl _)), rfl, rfl, running, rfl⟩

end Snappy.CompressBlock.ARM64

import SnappyProofs.CompressBlock.ARM64ProbeFrame
import SnappyProofs.CompressBlock.ARM64Prefix

namespace Snappy.CompressBlock.ARM64
open Arm64

private def saveStart : Instr := .logicalShift .W64 .ORR .x7 .xzr .x10 .LSL 0
private def skipMatched : Instr := .addSubImm .W64 .ADD .x10 .x10 4 false
private def advanceCandidate : Instr := .addSubImm .W64 .ADD .x16 .x15 4 false
private def copyOffset : Instr := .addSubShift .W64 .SUB .x16 .x7 .x15 .LSL 0
private def copyLength : Instr := .addSubShift .W64 .SUB .x17 .x10 .x7 .LSL 0

private theorem plusFour (a : Addr) : (evalAddSub .W64 .ADD a 4 none).1 = a + 4 := by
  simp only [evalAddSub, AddWithCarry64]
  bv_normalize

private theorem subtract (a b : Addr) : (evalAddSub .W64 .SUB a (b <<< 0) none).1 = a - b := by
  rw [BitVec.shiftLeft_zero]
  apply BitVec.eq_of_toNat_eq
  change ((1#65 + ((~~~b).setWidth 65 + a.setWidth 65)).setWidth 64).toNat = _
  simp only [BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_not]
  have ha := a.isLt
  have hb := b.isLt
  change ((1 + (((2 ^ 64 - 1 - b.toNat) % 2 ^ 65 + a.toNat % 2 ^ 65) %
    2 ^ 65)) % 2 ^ 65) % 2 ^ 64 = (2 ^ 64 - b.toNat + a.toNat) % 2 ^ 64
  omega

/-- Both match cursors start four bytes beyond the equal words. The
original match position is kept to calculate the copy offset and length. -/
theorem extension_setup {base : Addr} {s : State} (loaded : HasImage base s.mem)
    (running : s.status = .Running) (pc : s.pc = base + 288#64) :
    ∃ st, CountedSteps base s st 3 ∧ st.pc = base + 300#64 ∧ st.mem = s.mem ∧
      st.status = .Running ∧ st.readReg64 .x7 = s.readReg64 .x10 ∧
      st.readReg64 .x10 = s.readReg64 .x10 + 4 ∧
      st.readReg64 .x16 = s.readReg64 .x15 + 4 ∧ st.readReg64 .x15 = s.readReg64 .x15 ∧ ProbeFrame s st := by
  let recorded := (s.writeReg64 .x7 (s.readReg64 .x10)).advancePC
  have save := fetchedAt (s := s) (index := ⟨72, by rw [Image.arm64_size]; decide⟩)
    (inst := saveStart) loaded running pc (by decide +kernel)
  have saveEval : (program base).evalInst saveStart s = recorded := by
    change (s.writeReg64 .x7 (0#64 ||| (s.readReg64 .x10 <<< 0))).advancePC = _
    simp [recorded]
  rw [saveEval] at save
  have recPC : recorded.pc = base + 292#64 := by
    change s.pc + 4#64 = _
    rw [pc, BitVec.add_assoc]
    rfl
  let skipped := (recorded.writeReg64 .x10 (s.readReg64 .x10 + 4)).advancePC
  have skip := fetchedAt (s := recorded) (index := ⟨73, by rw [Image.arm64_size]; decide⟩)
    (inst := skipMatched) loaded running recPC (by decide +kernel)
  have skipEval : (program base).evalInst skipMatched recorded = skipped := by
    change (recorded.writeReg64 .x10 (evalAddSub .W64 .ADD (s.readReg64 .x10) 4 none).1).advancePC = _
    rw [plusFour]
  rw [skipEval] at skip
  have skippedPC : skipped.pc = base + 296#64 := by
    change recorded.pc + 4#64 = _
    rw [recPC, BitVec.add_assoc]
    rfl
  let finish := (skipped.writeReg64 .x16 (s.readReg64 .x15 + 4)).advancePC
  have advance := fetchedAt (s := skipped) (index := ⟨74, by rw [Image.arm64_size]; decide⟩)
    (inst := advanceCandidate) loaded running skippedPC (by decide +kernel)
  have advanceEval : (program base).evalInst advanceCandidate skipped = finish := by
    change (skipped.writeReg64 .x16 (evalAddSub .W64 .ADD (s.readReg64 .x15) 4 none).1).advancePC = _
    rw [plusFour]
  rw [advanceEval] at advance
  have finalPC : finish.pc = base + 300#64 := by
    change skipped.pc + 4#64 = _
    rw [skippedPC, BitVec.add_assoc]
    rfl
  exact ⟨finish, .step save (.step skip (.step advance (.refl _))), finalPC,
    rfl, running, rfl, rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩

/-- After extension, compute the absolute backward offset and number of
bytes covered by this match before entering the copy encoder. -/
theorem copy_setup {base : Addr} {s : State} (loaded : HasImage base s.mem)
    (running : s.status = .Running) (pc : s.pc = base + 336#64) :
    ∃ st, CountedSteps base s st 2 ∧ st.pc = base + 344#64 ∧ st.mem = s.mem ∧
      st.status = .Running ∧ st.readReg64 .x16 = s.readReg64 .x7 - s.readReg64 .x15 ∧
      st.readReg64 .x17 = s.readReg64 .x10 - s.readReg64 .x7 ∧
      st.readReg64 .x10 = s.readReg64 .x10 ∧ ProbeFrame s st := by
  let offset := (s.writeReg64 .x16 (s.readReg64 .x7 - s.readReg64 .x15)).advancePC
  have offsetStep := fetchedAt (s := s) (index := ⟨84, by rw [Image.arm64_size]; decide⟩)
    (inst := copyOffset) loaded running pc (by decide +kernel)
  have offsetEval : (program base).evalInst copyOffset s = offset := by
    change (s.writeReg64 .x16 (evalAddSub .W64 .SUB (s.readReg64 .x7) (s.readReg64 .x15 <<< 0) none).1).advancePC = _
    rw [subtract]
  rw [offsetEval] at offsetStep
  have offsetPC : offset.pc = base + 340#64 := by
    change s.pc + 4#64 = _
    rw [pc, BitVec.add_assoc]
    rfl
  let finish := (offset.writeReg64 .x17 (s.readReg64 .x10 - s.readReg64 .x7)).advancePC
  have lengthStep := fetchedAt (s := offset) (index := ⟨85, by rw [Image.arm64_size]; decide⟩)
    (inst := copyLength) loaded running offsetPC (by decide +kernel)
  have lengthEval : (program base).evalInst copyLength offset = finish := by
    change (offset.writeReg64 .x17 (evalAddSub .W64 .SUB (s.readReg64 .x10)
      (s.readReg64 .x7 <<< 0) none).1).advancePC = _
    rw [subtract]
  rw [lengthEval] at lengthStep
  have finalPC : finish.pc = base + 344#64 := by
    change offset.pc + 4#64 = _
    rw [offsetPC, BitVec.add_assoc]
    rfl
  exact ⟨finish, .step offsetStep (.step lengthStep (.refl _)), finalPC, rfl, running, rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩

end Snappy.CompressBlock.ARM64

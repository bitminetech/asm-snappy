import SnappyProofs.CompressBlock.ARM64ProbeFrame

namespace Snappy.CompressBlock.ARM64
open Arm64

private def markEmitted : Instr := .logicalShift .W64 .ORR .x9 .xzr .x10 .LSL 0
private def compareRemain : Instr := .addSubShift .W64 .SUBS .xzr .x10 .x8 .LSL 0
private def branchTail : Instr := .bCond .CS 80

/-- After copying a match, the compressor marks the covered input prefix
and checks whether another hash probe fits before the final literal. -/
theorem after_copy_check {base : Addr} {s : State} (loaded : HasImage base s.mem)
    (running : s.status = .Running) (pc : s.pc = base + 464#64) :
    ∃ st, CountedSteps base s st 3 ∧ st.mem = s.mem ∧ st.status = .Running ∧
      st.readReg64 .x9 = s.readReg64 .x10 ∧ st.readReg64 .x10 = s.readReg64 .x10 ∧
      st.readReg64 .x8 = s.readReg64 .x8 ∧ ProbeFrame (s.writeReg64 .x9 (s.readReg64 .x10)) st ∧
      st.pc = (if (s.readReg64 .x8).toNat ≤ (s.readReg64 .x10).toNat
        then base + 0x228#64 else base + 476#64) := by
  let marked := (s.writeReg64 .x9 (s.readReg64 .x10)).advancePC
  have mark := fetchedAt (s := s) (index := ⟨116, by rw [Image.arm64_size]; decide⟩)
    (inst := markEmitted) loaded running pc (by decide +kernel)
  have markEval : (program base).evalInst markEmitted s = marked := by
    change (s.writeReg64 .x9 (0#64 ||| (s.readReg64 .x10 <<< 0))).advancePC = _
    simp [marked]
  rw [markEval] at mark
  have markedPC : marked.pc = base + 468#64 := by
    change s.pc + 4#64 = _
    rw [pc, BitVec.add_assoc]
    rfl
  let flags := (evalAddSub .W64 .SUBS (s.readReg64 .x10) (s.readReg64 .x8 <<< 0) none).2.get!
  let compared := (marked.setPState flags).advancePC
  have cmp : FetchedStep base marked compared :=
    fetchedAt (s := marked) (index := ⟨117, by rw [Image.arm64_size]; decide⟩)
      (inst := compareRemain) loaded running markedPC (by decide +kernel)
  have comparedPC : compared.pc = base + 472#64 := by
    change marked.pc + 4#64 = _
    rw [markedPC, BitVec.add_assoc]
    rfl
  have carry : flags.c = decide ((s.readReg64 .x8).toNat ≤ (s.readReg64 .x10).toNat) := by
    dsimp only [flags]
    rw [BitVec.shiftLeft_zero, Snappy.ReadLength.ARM64.compare_carry]
  let finish := compared.setPC (if (s.readReg64 .x8).toNat ≤ (s.readReg64 .x10).toNat
    then base + 0x228#64 else base + 476#64)
  have branch := fetchedAt (s := compared) (index := ⟨118, by rw [Image.arm64_size]; decide⟩)
    (inst := branchTail) loaded running comparedPC (by decide +kernel)
  have eval : (program base).evalInst branchTail compared = finish := by
    change (if flags.c then compared.setPC (compared.pc + 80#64) else compared.advancePC) = _
    have fall : compared.advancePC = compared.setPC (base + 476#64) := by
      change compared.setPC (compared.pc + 4#64) = _
      rw [comparedPC, BitVec.add_assoc]
      rfl
    rw [carry, fall, comparedPC, BitVec.add_assoc]
    change (if decide ((s.readReg64 .x8).toNat ≤ (s.readReg64 .x10).toNat)
      then compared.setPC (base + 0x228#64) else compared.setPC (base + 476#64)) = _
    simp [finish]
    split <;> rfl
  rw [eval] at branch
  exact ⟨finish, .step mark (.step cmp (.step branch (.refl _))), rfl, running, rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl⟩


private def setEnd : Instr := .logicalShift .W64 .ORR .x10 .xzr .x4 .LSL 0
private def comparePending : Instr := .addSubShift .W64 .SUBS .xzr .x9 .x4 .LSL 0
private def branchRelease : Instr := .bCond .CS 252
private def skipToRelease : Instr := .b 132

/-- At the end of scanning, set the literal's endpoint to the source
length and skip literal emission if all bytes are already covered. -/
theorem final_literal_check {base : Addr} {s : State} (loaded : HasImage base s.mem)
    (running : s.status = .Running) (pc : s.pc = base + 0x228#64) :
    ∃ st, CountedSteps base s st 3 ∧ st.mem = s.mem ∧ st.status = .Running ∧
      st.readReg64 .x10 = s.readReg64 .x4 ∧ st.readReg64 .x9 = s.readReg64 .x9 ∧
      st.readReg64 .x3 = s.readReg64 .x3 ∧ st.readReg64 .x4 = s.readReg64 .x4 ∧
      st.readReg64 .x5 = s.readReg64 .x5 ∧
      st.pc = (if (s.readReg64 .x4).toNat ≤ (s.readReg64 .x9).toNat
        then base + 0x32c#64 else base + 564#64) := by
  let marked := (s.writeReg64 .x10 (s.readReg64 .x4)).advancePC
  have mark := fetchedAt (s := s) (index := ⟨138, by rw [Image.arm64_size]; decide⟩)
    (inst := setEnd) loaded running pc (by decide +kernel)
  have markEval : (program base).evalInst setEnd s = marked := by
    change (s.writeReg64 .x10 (0#64 ||| (s.readReg64 .x4 <<< 0))).advancePC = _
    simp [marked]
  rw [markEval] at mark
  have markedPC : marked.pc = base + 556#64 := by
    change s.pc + 4#64 = _
    rw [pc, BitVec.add_assoc]
    rfl
  let flags := (evalAddSub .W64 .SUBS (s.readReg64 .x9) (s.readReg64 .x4 <<< 0) none).2.get!
  let compared := (marked.setPState flags).advancePC
  have cmp : FetchedStep base marked compared :=
    fetchedAt (s := marked) (index := ⟨139, by rw [Image.arm64_size]; decide⟩)
      (inst := comparePending) loaded running markedPC (by decide +kernel)
  have comparedPC : compared.pc = base + 560#64 := by
    change marked.pc + 4#64 = _
    rw [markedPC, BitVec.add_assoc]
    rfl
  have carry : flags.c = decide ((s.readReg64 .x4).toNat ≤ (s.readReg64 .x9).toNat) := by
    dsimp only [flags]
    rw [BitVec.shiftLeft_zero, Snappy.ReadLength.ARM64.compare_carry]
  let finish := compared.setPC (if (s.readReg64 .x4).toNat ≤ (s.readReg64 .x9).toNat
    then base + 0x32c#64 else base + 564#64)
  have branch := fetchedAt (s := compared) (index := ⟨140, by rw [Image.arm64_size]; decide⟩)
    (inst := branchRelease) loaded running comparedPC (by decide +kernel)
  have eval : (program base).evalInst branchRelease compared = finish := by
    change (if flags.c then compared.setPC (compared.pc + 252#64) else compared.advancePC) = _
    have fall : compared.advancePC = compared.setPC (base + 564#64) := by
      change compared.setPC (compared.pc + 4#64) = _
      rw [comparedPC, BitVec.add_assoc]
      rfl
    rw [carry, fall, comparedPC, BitVec.add_assoc]
    change (if decide ((s.readReg64 .x4).toNat ≤ (s.readReg64 .x9).toNat)
      then compared.setPC (base + 0x32c#64) else compared.setPC (base + 564#64)) = _
    simp [finish]
    split <;> rfl
  rw [eval] at branch
  exact ⟨finish, .step mark (.step cmp (.step branch (.refl _))), rfl, running, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The final literal falls through to a single branch to the common
cursor publication block. -/
theorem after_final_literal {base : Addr} {s : State} (loaded : HasImage base s.mem)
    (running : s.status = .Running) (pc : s.pc = base + 680#64) :
    FetchedStep base s (s.setPC (base + 0x32c#64)) := by
  have branch := fetchedAt (s := s) (index := ⟨170, by rw [Image.arm64_size]; decide⟩)
    (inst := skipToRelease) loaded running pc (by decide +kernel)
  have eval : (program base).evalInst skipToRelease s = s.setPC (base + 0x32c#64) := by
    change s.setPC (s.pc + 132#64) = _
    rw [pc, BitVec.add_assoc]
    rfl
  rw [eval] at branch
  exact branch

end Snappy.CompressBlock.ARM64

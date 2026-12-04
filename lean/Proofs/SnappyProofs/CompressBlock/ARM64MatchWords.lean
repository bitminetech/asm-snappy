import SnappyProofs.CompressBlock.ARM64ProbeFrame

namespace Snappy.CompressBlock.ARM64

open Arm64

private def loadActiveWord : Instr := .ldr .W32 .W32 false .x16 (.RegOffset .x3 .x10 .UXTX 0)
private def loadCandidateWord : Instr := .ldr .W32 .W32 false .x17 (.RegOffset .x3 .x15 .UXTX 0)
private def compareWords : Instr := .addSubShift .W32 .SUBS .xzr .x16 .x17 .LSL 0
private def branchNoMatch : Instr := .bCond .NE (-56)

def activeWordAddress (s : State) : Addr := s.readReg64 .x3 + s.readReg64 .x10
def candidateWordAddress (s : State) : Addr := s.readReg64 .x3 + s.readReg64 .x15

theorem compare_word_zero (a b : BitVec 32) :
    (evalAddSub .W32 .SUBS (a.zeroExtend 64) (b.zeroExtend 64) none).2.get!.z = (a == b) := by
  have trunc (x : BitVec 32) : (x.zeroExtend 64).truncate 32 = x := by bv_normalize
  change (AddWithCarry32 ((a.zeroExtend 64).truncate 32)
    (~~~((b.zeroExtend 64).truncate 32)) true).2.z = _
  rw [trunc, trunc]
  change ((1#33 + ((~~~b).setWidth 33 + a.setWidth 33)).truncate 32 == 0#32) = (a == b)
  have diff : (1#33 + ((~~~b).setWidth 33 + a.setWidth 33)).truncate 32 = a - b := by
    apply BitVec.eq_of_toNat_eq
    change ((1#33 + ((~~~b).setWidth 33 + a.setWidth 33)).setWidth 32).toNat = _
    simp only [BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_not]
    have ha := a.isLt
    have hb := b.isLt
    change ((1 + (((2 ^ 32 - 1 - b.toNat) % 2 ^ 33 + a.toNat % 2 ^ 33) %
      2 ^ 33)) % 2 ^ 33) % 2 ^ 32 =
      (2 ^ 32 - b.toNat + a.toNat) % 2 ^ 32
    omega
  rw [diff]
  by_cases equal : a = b
  · subst a
    simp
  · have nonzero : a - b ≠ 0#32 := by
      intro zero
      apply equal
      rw [← BitVec.sub_add_cancel a b, zero, BitVec.zero_add]
    rw [beq_eq_false_iff_ne.mpr nonzero, beq_eq_false_iff_ne.mpr equal]

/-- The probe compares four source bytes against four candidate bytes.
A mismatch returns to the skip loop, while a match falls through to
literal emission without modifying the source or table. -/
theorem candidate_match {base : Addr} {s : State} (loaded : HasImage base s.mem)
    (running : s.status = .Running) (pc : s.pc = base + 156#64)
    (allowActive : s.mem.canRead (activeWordAddress s) 4 = true)
    (allowCandidate : s.mem.canRead (candidateWordAddress s) 4 = true) :
    ∃ st, CountedSteps base s st 4 ∧ st.mem = s.mem ∧ st.status = .Running ∧
      st.readReg64 .x10 = s.readReg64 .x10 ∧ st.readReg64 .x15 = s.readReg64 .x15 ∧
      st.readReg64 .x11 = s.readReg64 .x11 ∧ st.readReg64 .x13 = s.readReg64 .x13 ∧
      st.readReg64 .x14 = s.readReg64 .x14 ∧ ProbeFrame s st ∧
      st.pc = (if s.mem.read32 (activeWordAddress s) = s.mem.read32 (candidateWordAddress s)
        then base + 172#64 else base + 112#64) := by
  let active := s.mem.read32 (activeWordAddress s)
  let candidate := s.mem.read32 (candidateWordAddress s)
  let activeLoaded := (s.writeReg .W32 .x16 (active.zeroExtend 64)).advancePC
  have loadActive := fetchedAt (s := s) (index := ⟨39, by rw [Image.arm64_size]; decide⟩)
    (inst := loadActiveWord) loaded running pc (by decide +kernel)
  have evalActive : (program base).evalInst loadActiveWord s = activeLoaded := by
    have permission : s.mem.canRead (s.readReg64 (.gpr 3#5) + s.readReg64 .x10) 4 = true := allowActive
    simp [Program.evalInst, loadActiveWord, execInstWithSvc, checkAddrSPAligned,
      checkRegSPAligned, AddrMode.baseReg, evalAddrMode, extendVal, MemWidth.bytes, Reg.x3,
      permission, Memory.readSized, activeLoaded, active, activeWordAddress]
  rw [evalActive] at loadActive
  have activePC : activeLoaded.pc = base + 160#64 := by
    change s.pc + 4#64 = _
    rw [pc, BitVec.add_assoc]
    rfl
  let matched := (activeLoaded.writeReg .W32 .x17 (candidate.zeroExtend 64)).advancePC
  have loadCandidate := fetchedAt (s := activeLoaded) (index := ⟨40, by rw [Image.arm64_size]; decide⟩)
    (inst := loadCandidateWord) loaded running activePC (by decide +kernel)
  have evalCandidate : (program base).evalInst loadCandidateWord activeLoaded = matched := by
    have addr : activeLoaded.readReg64 (.gpr 3#5) + activeLoaded.readReg64 .x15 =
        candidateWordAddress s := rfl
    have memory : activeLoaded.mem = s.mem := rfl
    simp [Program.evalInst, loadCandidateWord, execInstWithSvc, checkAddrSPAligned,
      checkRegSPAligned, AddrMode.baseReg, evalAddrMode, extendVal, MemWidth.bytes, Reg.x3,
      addr, memory, allowCandidate, Memory.readSized, matched, candidate]
  rw [evalCandidate] at loadCandidate
  have matchedPC : matched.pc = base + 164#64 := by
    change activeLoaded.pc + 4#64 = _
    rw [activePC, BitVec.add_assoc]
    rfl
  let compared := (program base).evalInst compareWords matched
  have compare : FetchedStep base matched compared :=
    fetchedAt (s := matched) (index := ⟨41, by rw [Image.arm64_size]; decide⟩)
      (inst := compareWords) loaded running matchedPC (by decide +kernel)
  have cmpPC : compared.pc = base + 168#64 := by
    change matched.pc + 4#64 = _
    rw [matchedPC, BitVec.add_assoc]
    rfl
  have zeroFlag : compared.pstate.z = (active == candidate) := by
    have asRead (w : BitVec 32) : (w.zeroExtend 64).truncate 32 = w := by bv_normalize
    have leftWord : matched.readReg32 .x16 = active := by
      change (((active.zeroExtend 64).truncate 32).zeroExtend 64).truncate 32 = active
      rw [asRead, asRead]
    have rightWord : matched.readReg32 .x17 = candidate := by
      change (((candidate.zeroExtend 64).truncate 32).zeroExtend 64).truncate 32 = candidate
      rw [asRead, asRead]
    change (evalAddSub .W32 .SUBS ((matched.readReg32 .x16).zeroExtend 64)
      (shiftVal .W32 ((matched.readReg32 .x17).zeroExtend 64) .LSL 0) none).2.get!.z = _
    rw [leftWord, rightWord]
    have shift : shiftVal .W32 (candidate.zeroExtend 64) .LSL 0 = candidate.zeroExtend 64 := by
      simp [shiftVal, shift32, asRead]
    rw [shift, compare_word_zero]
  let finish := compared.setPC (if active = candidate then base + 172#64 else base + 112#64)
  have branch := fetchedAt (s := compared) (index := ⟨42, by rw [Image.arm64_size]; decide⟩)
    (inst := branchNoMatch) loaded running cmpPC (by decide +kernel)
  have evalBranch : (program base).evalInst branchNoMatch compared = finish := by
    change (if !compared.pstate.z then compared.setPC (compared.pc + (-56#64))
      else compared.advancePC) = _
    have proceed : compared.advancePC = compared.setPC (base + 172#64) := by
      change compared.setPC (compared.pc + 4#64) = _
      rw [cmpPC, BitVec.add_assoc]
      rfl
    rw [zeroFlag, cmpPC, BitVec.add_assoc, proceed]
    change (if !(active == candidate) then compared.setPC (base + 112#64)
      else compared.setPC (base + 172#64)) = _
    by_cases eq : active = candidate
    · have beq : (active == candidate) = true := beq_iff_eq.mpr eq
      rw [beq]
      simp [finish, eq]
    · have beq : (active == candidate) = false := beq_eq_false_iff_ne.mpr eq
      rw [beq]
      simp [finish, eq]
  rw [evalBranch] at branch
  exact ⟨finish, .step loadActive (.step loadCandidate (.step compare (.step branch (.refl _)))),
    rfl, running, rfl, rfl, rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl⟩

end Snappy.CompressBlock.ARM64

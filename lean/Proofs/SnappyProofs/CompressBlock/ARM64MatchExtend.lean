import SnappyProofs.CompressBlock.ARM64MatchWords
import SnappyProofs.CompressBlock.ARM64ProbeFrame

namespace Snappy.CompressBlock.ARM64

open Arm64

/-- Live values that the match extension leaves intact until copy setup. -/
structure MatchFrame (before after : State) : Prop where
  probe : ProbeFrame before after
  first : after.readReg64 .x7 = before.readReg64 .x7
  candidate : after.readReg64 .x15 = before.readReg64 .x15

theorem MatchFrame.trans {a b c : State} (ab : MatchFrame a b) (bc : MatchFrame b c) :
    MatchFrame a c := ⟨ab.probe.trans bc.probe, bc.first.trans ab.first, bc.candidate.trans ab.candidate⟩

theorem MatchFrame.ofRegisters {a b : State} (eq : b.regs = a.regs) : MatchFrame a b := by
  refine ⟨ProbeFrame.ofRegisters eq, ?_, ?_⟩ <;> simp only [State.readReg64, eq]

private def extentCompare : Instr := .addSubShift .W64 .SUBS .xzr .x10 .x4 .LSL 0
private def extentBranch : Instr := .bCond .CS 32
private def previousByte : Instr := .ldr .W32 .B8 false .x17 (.RegOffset .x3 .x16 .UXTX 0)
private def currentByte : Instr := .ldr .W32 .B8 false .x0 (.RegOffset .x3 .x10 .UXTX 0)
private def byteCompare : Instr := .addSubShift .W32 .SUBS .xzr .x17 .x0 .LSL 0
private def mismatchBranch : Instr := .bCond .NE 16
private def increasePrevious : Instr := .addSubImm .W64 .ADD .x16 .x16 1 false
private def increaseCurrent : Instr := .addSubImm .W64 .ADD .x10 .x10 1 false
private def extendAgain : Instr := .b (-32)

/-- The match extension checks the input endpoint before reading either
of the next two bytes. -/
theorem extension_end_guard {base : Addr} {s : State} (loaded : HasImage base s.mem)
    (running : s.status = .Running) (pc : s.pc = base + 300#64) :
    ∃ st, CountedSteps base s st 2 ∧ st.mem = s.mem ∧ st.status = .Running ∧ st.regs = s.regs ∧
      st.pc = (if (s.readReg64 .x4).toNat ≤ (s.readReg64 .x10).toNat
        then base + 336#64 else base + 308#64) := by
  let flags := (evalAddSub .W64 .SUBS (s.readReg64 .x10) (s.readReg64 .x4 <<< 0) none).2.get!
  let compared := (s.setPState flags).advancePC
  have cmp : FetchedStep base s compared :=
    fetchedAt (s := s) (index := ⟨75, by rw [Image.arm64_size]; decide⟩)
      (inst := extentCompare) loaded running pc (by decide +kernel)
  have cmpPC : compared.pc = base + 304#64 := by
    change s.pc + 4#64 = _
    rw [pc, BitVec.add_assoc]
    rfl
  have carry : flags.c = decide ((s.readReg64 .x4).toNat ≤ (s.readReg64 .x10).toNat) := by
    dsimp only [flags]
    rw [BitVec.shiftLeft_zero, Snappy.ReadLength.ARM64.compare_carry]
  let target := if (s.readReg64 .x4).toNat ≤ (s.readReg64 .x10).toNat
    then base + 336#64 else base + 308#64
  let finish := compared.setPC target
  have branch := fetchedAt (s := compared) (index := ⟨76, by rw [Image.arm64_size]; decide⟩)
    (inst := extentBranch) loaded running cmpPC (by decide +kernel)
  have branchEval : (program base).evalInst extentBranch compared = finish := by
    change (if flags.c then compared.setPC (compared.pc + 32#64)
      else compared.advancePC) = _
    have proceed : compared.advancePC = compared.setPC (base + 308#64) := by
      change compared.setPC (compared.pc + 4#64) = _
      rw [cmpPC, BitVec.add_assoc]
      rfl
    rw [carry, cmpPC, BitVec.add_assoc, proceed]
    change (if decide ((s.readReg64 .x4).toNat ≤ (s.readReg64 .x10).toNat) then
      compared.setPC (base + 336#64) else compared.setPC (base + 308#64)) = _
    simp [finish, target]
    split <;> rfl
  rw [branchEval] at branch
  exact ⟨finish, .step cmp (.step branch (.refl _)), rfl, running, rfl, rfl⟩

def previousAddress (s : State) : Addr := s.readReg64 .x3 + s.readReg64 .x16
def currentAddress (s : State) : Addr := s.readReg64 .x3 + s.readReg64 .x10


/-- The extension loads one byte at each cursor. A mismatch goes to
copy emission, while equality permits advancing both cursors. -/
theorem extension_bytes {base : Addr} {s : State} (loaded : HasImage base s.mem)
    (running : s.status = .Running) (pc : s.pc = base + 308#64)
    (allowPrevious : s.mem.canRead (previousAddress s) 1 = true)
    (allowCurrent : s.mem.canRead (currentAddress s) 1 = true) :
    ∃ st, CountedSteps base s st 4 ∧ st.mem = s.mem ∧ st.status = .Running ∧
      st.readReg64 .x3 = s.readReg64 .x3 ∧ st.readReg64 .x4 = s.readReg64 .x4 ∧
      st.readReg64 .x16 = s.readReg64 .x16 ∧ st.readReg64 .x10 = s.readReg64 .x10 ∧
      MatchFrame s st ∧
      st.pc = (if s.mem.read8 (previousAddress s) = s.mem.read8 (currentAddress s)
        then base + 324#64 else base + 336#64) := by
  let previous := s.mem.read8 (previousAddress s)
  let current := s.mem.read8 (currentAddress s)
  let fetchedPrevious := (s.writeReg .W32 .x17 (previous.zeroExtend 64)).advancePC
  have loadPrev := fetchedAt (s := s) (index := ⟨77, by rw [Image.arm64_size]; decide⟩)
    (inst := previousByte) loaded running pc (by decide +kernel)
  have prevEval : (program base).evalInst previousByte s = fetchedPrevious := by
    have grant : s.mem.canRead (s.readReg64 (.gpr 3#5) + s.readReg64 .x16) 1 = true := allowPrevious
    simp [Program.evalInst, previousByte, execInstWithSvc, checkAddrSPAligned, checkRegSPAligned,
      AddrMode.baseReg, evalAddrMode, extendVal, MemWidth.bytes, Reg.x3, grant, Memory.readSized,
      fetchedPrevious, previous, previousAddress]
  rw [prevEval] at loadPrev
  have partialPC : fetchedPrevious.pc = base + 312#64 := by
    change s.pc + 4#64 = _
    rw [pc, BitVec.add_assoc]
    rfl
  let both := (fetchedPrevious.writeReg .W32 .x0 (current.zeroExtend 64)).advancePC
  have loadCur := fetchedAt (s := fetchedPrevious) (index := ⟨78, by rw [Image.arm64_size]; decide⟩)
    (inst := currentByte) loaded running partialPC (by decide +kernel)
  have curEval : (program base).evalInst currentByte fetchedPrevious = both := by
    have address : fetchedPrevious.readReg64 (.gpr 3#5) + fetchedPrevious.readReg64 .x10 = currentAddress s := rfl
    have sameMem : fetchedPrevious.mem = s.mem := rfl
    simp [Program.evalInst, currentByte, execInstWithSvc, checkAddrSPAligned, checkRegSPAligned,
      AddrMode.baseReg, evalAddrMode, extendVal, MemWidth.bytes, Reg.x3, address, sameMem,
      allowCurrent, Memory.readSized, both, current]
  rw [curEval] at loadCur
  have bothPC : both.pc = base + 316#64 := by
    change fetchedPrevious.pc + 4#64 = _
    rw [partialPC, BitVec.add_assoc]
    rfl
  let compared := (program base).evalInst byteCompare both
  have cmp : FetchedStep base both compared :=
    fetchedAt (s := both) (index := ⟨79, by rw [Image.arm64_size]; decide⟩)
      (inst := byteCompare) loaded running bothPC (by decide +kernel)
  have cmpPC : compared.pc = base + 320#64 := by
    change both.pc + 4#64 = _
    rw [bothPC, BitVec.add_assoc]
    rfl
  have zeroFlag : compared.pstate.z = (previous == current) := by
    have widen (x : BitVec 8) : (((x.setWidth 64).setWidth 32).setWidth 64).setWidth 32 =
        x.setWidth 32 := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_setWidth]
      have bound := x.isLt
      omega
    have prevReg : both.readReg32 .x17 = previous.zeroExtend 32 := widen previous
    have curReg : both.readReg32 .x0 = current.zeroExtend 32 := widen current
    change (evalAddSub .W32 .SUBS ((both.readReg32 .x17).zeroExtend 64)
      (shiftVal .W32 ((both.readReg32 .x0).zeroExtend 64) .LSL 0) none).2.get!.z = _
    rw [prevReg, curReg]
    have shift (x : BitVec 32) : shiftVal .W32 (x.zeroExtend 64) .LSL 0 = x.zeroExtend 64 := by
      simp [shiftVal, shift32]
    rw [shift, compare_word_zero]
    by_cases eq : previous = current
    · rw [eq]
      simp
    · have widenNe : previous.zeroExtend 32 ≠ current.zeroExtend 32 := by
        intro same
        have nums := congrArg BitVec.toNat same
        apply eq
        apply BitVec.eq_of_toNat_eq
        simpa only [BitVec.toNat_setWidth_of_le (by decide : 8 ≤ 32)] using nums
      rw [beq_eq_false_iff_ne.mpr widenNe, beq_eq_false_iff_ne.mpr eq]
  let finish := compared.setPC (if previous = current then base + 324#64 else base + 336#64)
  have branch := fetchedAt (s := compared) (index := ⟨80, by rw [Image.arm64_size]; decide⟩)
    (inst := mismatchBranch) loaded running cmpPC (by decide +kernel)
  have branchEval : (program base).evalInst mismatchBranch compared = finish := by
    change (if !compared.pstate.z then compared.setPC (compared.pc + 16#64)
      else compared.advancePC) = _
    have proceed : compared.advancePC = compared.setPC (base + 324#64) := by
      change compared.setPC (compared.pc + 4#64) = _
      rw [cmpPC, BitVec.add_assoc]
      rfl
    rw [zeroFlag, cmpPC, BitVec.add_assoc, proceed]
    change (if !(previous == current) then compared.setPC (base + 336#64)
      else compared.setPC (base + 324#64)) = _
    by_cases eq : previous = current
    · rw [beq_iff_eq.mpr eq]
      simp [finish, eq]
    · rw [beq_eq_false_iff_ne.mpr eq]
      simp [finish, eq]
  rw [branchEval] at branch
  exact ⟨finish, .step loadPrev (.step loadCur (.step cmp (.step branch (.refl _)))),
    rfl, running, rfl, rfl, rfl, rfl, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩, rfl⟩


private theorem add_one_result (x : Addr) : (evalAddSub .W64 .ADD x 1 none).1 = x + 1 := by
  simp only [evalAddSub, AddWithCarry64]
  bv_normalize

/-- On equality, increment both match cursors and return to the
bounds check. This maintains the copy offset. -/
theorem extension_advance {base : Addr} {s : State} (loaded : HasImage base s.mem)
    (running : s.status = .Running) (pc : s.pc = base + 324#64) :
    ∃ st, CountedSteps base s st 3 ∧ st.pc = base + 300#64 ∧
      st.mem = s.mem ∧ st.status = .Running ∧ st.readReg64 .x3 = s.readReg64 .x3 ∧
      st.readReg64 .x4 = s.readReg64 .x4 ∧ st.readReg64 .x16 = s.readReg64 .x16 + 1 ∧
      st.readReg64 .x10 = s.readReg64 .x10 + 1 ∧ MatchFrame s st := by
  let prev := (s.writeReg64 .x16 (s.readReg64 .x16 + 1)).advancePC
  have m := fetchedAt (s := s) (index := ⟨81, by rw [Image.arm64_size]; decide⟩)
    (inst := increasePrevious) loaded running pc (by decide +kernel)
  have mEval : (program base).evalInst increasePrevious s = prev := by
    change (s.writeReg64 .x16 (evalAddSub .W64 .ADD (s.readReg64 .x16) 1 none).1).advancePC = _
    rw [add_one_result]
  rw [mEval] at m
  have prevPC : prev.pc = base + 328#64 := by
    change s.pc + 4#64 = _
    rw [pc, BitVec.add_assoc]
    rfl
  let curr := (prev.writeReg64 .x10 (s.readReg64 .x10 + 1)).advancePC
  have n := fetchedAt (s := prev) (index := ⟨82, by rw [Image.arm64_size]; decide⟩)
    (inst := increaseCurrent) loaded running prevPC (by decide +kernel)
  have nEval : (program base).evalInst increaseCurrent prev = curr := by
    change (prev.writeReg64 .x10 (evalAddSub .W64 .ADD (s.readReg64 .x10) 1 none).1).advancePC = _
    rw [add_one_result]
  rw [nEval] at n
  have currPC : curr.pc = base + 332#64 := by
    change prev.pc + 4#64 = _
    rw [prevPC, BitVec.add_assoc]
    rfl
  let finish := curr.setPC (base + 300#64)
  have back := fetchedAt (s := curr) (index := ⟨83, by rw [Image.arm64_size]; decide⟩)
    (inst := extendAgain) loaded running currPC (by decide +kernel)
  have backEval : (program base).evalInst extendAgain curr = finish := by
    change curr.setPC (curr.pc + (-32#64)) = _
    rw [currPC, BitVec.add_assoc]
    rfl
  rw [backEval] at back
  exact ⟨finish, .step m (.step n (.step back (.refl _))), rfl, rfl, running, rfl, rfl, rfl, rfl, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩⟩

end Snappy.CompressBlock.ARM64

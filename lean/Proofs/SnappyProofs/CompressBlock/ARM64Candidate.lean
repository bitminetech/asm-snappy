import SnappyProofs.CompressBlock.ARM64Permissions
import SnappyProofs.CompressBlock.ARM64ProbeFrame

namespace Snappy.CompressBlock.ARM64

open Arm64

private def fetchCandidate (index : Reg) : Instr := .ldr .W32 .H16 false .x15 (.RegOffset .x1 index .UXTX 1)
private def putPosition (index : Reg) : Instr := .str .H16 .x10 (.RegOffset .x1 index .UXTX 1)

def hashSlotWith (s : State) (index : Reg) : Addr := s.readReg64 .x1 + (s.readReg64 index <<< 1)
def hashSlot (s : State) : Addr := hashSlotWith s .x11

def updateCandidateTableWith (s : State) (index : Reg) : Memory :=
  s.mem.write16 (hashSlotWith s index) ((s.readReg64 .x10).truncate 16)

def updateCandidateTable (s : State) : Memory := updateCandidateTableWith s .x11

private theorem candidate_probe_with {base : Addr} {s : State} {reg : Reg}
    {loadSite storeSite : Fin Image.arm64Words.length}
    (notResult : reg ≠ .x15)
    (loaded : HasImage base s.mem)
    (running : s.status = .Running) (pc : s.pc = base + BitVec.ofNat 64 (4 * loadSite.val))
    (nextPC : s.pc + 4#64 = base + BitVec.ofNat 64 (4 * storeSite.val))
    (decodedLoad : decode Image.arm64Words[loadSite] = some (fetchCandidate reg))
    (decodedStore : decode Image.arm64Words[storeSite] = some (putPosition reg))
    (readable : s.mem.canRead (hashSlotWith s reg) 2 = true)
    (writable : s.mem.canWrite (hashSlotWith s reg) 2 = true) :
    ∃ st, CountedSteps base s st 2 ∧ st.pc = s.pc + 8#64 ∧
      st.mem = updateCandidateTableWith s reg ∧ st.status = .Running ∧
      st.readReg64 .x15 = (s.mem.read16 (hashSlotWith s reg)).zeroExtend 64 ∧
      st.readReg64 .x10 = s.readReg64 .x10 ∧ st.readReg64 .x14 = s.readReg64 .x14 ∧
      st.readReg64 .x13 = s.readReg64 .x13 ∧ ProbeFrame s st ∧
      st.readReg64 .x16 = s.readReg64 .x16 := by
  let candidate := s.mem.read16 (hashSlotWith s reg)
  let fetched := (s.writeReg .W32 .x15 (candidate.zeroExtend 64)).advancePC
  have load := fetchedAt (s := s) (index := loadSite) loaded running pc decodedLoad
  have loadEval : (program base).evalInst (fetchCandidate reg) s = fetched := by
    have permission : s.mem.canRead (s.readReg64 (.gpr 1#5) + (s.readReg64 reg <<< 1)) 2 = true := readable
    simp [Program.evalInst, fetchCandidate, execInstWithSvc, checkAddrSPAligned, checkRegSPAligned,
      AddrMode.baseReg, evalAddrMode, extendVal, MemWidth.bytes, Reg.x1, permission, Memory.readSized,
      fetched, candidate, hashSlotWith]
  rw [loadEval] at load
  let finish := (fetched.setMem (updateCandidateTableWith s reg)).advancePC
  have store := fetchedAt (s := fetched) (index := storeSite) loaded running nextPC decodedStore
  have storeEval : (program base).evalInst (putPosition reg) fetched = finish := by
    have kept : fetched.readReg64 reg = s.readReg64 reg := by
      cases reg
      case gpr i =>
        have different : i ≠ 15#5 := by
          intro eq
          apply notResult
          cases eq
          rfl
        simp [fetched, State.advancePC, State.readReg64, State.writeReg, State.writeReg64,
          RegFile.read, RegFile.write, different]
      case sp => rfl
      case xzr => rfl
    have addr : fetched.readReg64 (.gpr 1#5) + (fetched.readReg64 reg <<< 1) = hashSlotWith s reg := by
      rw [kept]
      rfl
    have position : fetched.readReg64 .x10 = s.readReg64 .x10 := rfl
    have mem : fetched.mem = s.mem := rfl
    simp [Program.evalInst, putPosition, execInstWithSvc, checkAddrSPAligned, checkRegSPAligned,
      AddrMode.baseReg, evalAddrMode, extendVal, MemWidth.bytes, Reg.x1, addr, mem, writable,
      position, Memory.writeSized, finish, updateCandidateTableWith]
  rw [storeEval] at store
  have donePC : finish.pc = s.pc + 8#64 := by
    change s.pc + 4#64 + 4#64 = _
    rw [BitVec.add_assoc]
    rfl
  refine ⟨finish, .step load (.step store (.refl _)), donePC, rfl, running, ?_, rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl⟩
  apply BitVec.eq_of_toNat_eq
  change (((candidate.setWidth 64).setWidth 32).setWidth 64).toNat = (candidate.setWidth 64).toNat
  simp only [BitVec.toNat_setWidth]
  have fit := candidate.isLt
  omega

/-- The initial hash probe reads the old candidate and replaces its
slot with the current 16-bit position. -/
theorem candidate_probe {base : Addr} {s : State} (loaded : HasImage base s.mem)
    (running : s.status = .Running) (pc : s.pc = base + 136#64)
    (readable : s.mem.canRead (hashSlot s) 2 = true)
    (writable : s.mem.canWrite (hashSlot s) 2 = true) :
    ∃ st, CountedSteps base s st 2 ∧ st.pc = base + 144#64 ∧
      st.mem = updateCandidateTable s ∧ st.status = .Running ∧
      st.readReg64 .x15 = (s.mem.read16 (hashSlot s)).zeroExtend 64 ∧
      st.readReg64 .x10 = s.readReg64 .x10 ∧ st.readReg64 .x14 = s.readReg64 .x14 ∧
      st.readReg64 .x13 = s.readReg64 .x13 ∧ ProbeFrame s st := by
  obtain ⟨st, run, finish, mem, status, found, current, next, skip, frame, _⟩ :=
    candidate_probe_with (reg := .x11) (loadSite := ⟨34, by rw [Image.arm64_size]; decide⟩)
      (storeSite := ⟨35, by rw [Image.arm64_size]; decide⟩) (by decide +kernel)
      loaded running pc (by rw [pc, BitVec.add_assoc]; rfl)
      (by decide +kernel) (by decide +kernel) readable writable
  rw [pc, BitVec.add_assoc] at finish
  exact ⟨st, run, finish, mem, status, found, current, next, skip, frame⟩

/-- The immediate re-probe uses the new hash in x17 while retaining the
loaded source window in x16. -/
theorem next_candidate_probe {base : Addr} {s : State} (loaded : HasImage base s.mem)
    (running : s.status = .Running) (pc : s.pc = base + 512#64)
    (readable : s.mem.canRead (hashSlotWith s .x17) 2 = true)
    (writable : s.mem.canWrite (hashSlotWith s .x17) 2 = true) :
    ∃ st, CountedSteps base s st 2 ∧ st.pc = base + 520#64 ∧
      st.mem = updateCandidateTableWith s .x17 ∧ st.status = .Running ∧
      st.readReg64 .x15 = (s.mem.read16 (hashSlotWith s .x17)).zeroExtend 64 ∧
      st.readReg64 .x10 = s.readReg64 .x10 ∧ st.readReg64 .x16 = s.readReg64 .x16 ∧
      ProbeFrame s st := by
  obtain ⟨st, run, finish, mem, status, found, current, _, _, frame, window⟩ :=
    candidate_probe_with (reg := .x17) (loadSite := ⟨128, by rw [Image.arm64_size]; decide⟩)
      (storeSite := ⟨129, by rw [Image.arm64_size]; decide⟩) (by decide +kernel)
      loaded running pc (by rw [pc, BitVec.add_assoc]; rfl)
      (by decide +kernel) (by decide +kernel) readable writable
  rw [pc, BitVec.add_assoc] at finish
  exact ⟨st, run, finish, mem, status, found, current, window, frame⟩

theorem candidate_update_preserves_image {base : Addr} {s : State}
    (loaded : HasImage base s.mem) (outside : OutsideCode base (hashSlot s))
    (outsideNext : OutsideCode base (hashSlot s + 1#64)) :
    HasImage base (updateCandidateTable s) := by
  unfold updateCandidateTable updateCandidateTableWith Memory.write16
  exact write_byte_preserves_image (write_byte_preserves_image loaded (by rwa [BitVec.add_zero]))
    outsideNext

end Snappy.CompressBlock.ARM64

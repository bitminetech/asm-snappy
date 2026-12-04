import SnappyProofs.CompressBlock.ARM64Search
import SnappyProofs.CompressBlock.ARM64Candidate
import SnappyProofs.CompressBlock.ARM64Hash
import SnappyProofs.CompressBlock.ARM64MatchWords

namespace Snappy.CompressBlock.ARM64
open Arm64

def nextProbe (s : State) : Addr := s.readReg64 .x14 + (s.readReg64 .x13 >>> 5)
def probeMemory (s : State) : Memory := s.mem.write16 (hashSlot s) ((s.readReg64 .x14).truncate 16)
def probeCandidate (s : State) : Addr := (s.mem.read16 (hashSlot s)).zeroExtend 64

def probeMatches (s : State) : Prop :=
  (probeMemory s).read32 (s.readReg64 .x3 + s.readReg64 .x14) =
    (probeMemory s).read32 (s.readReg64 .x3 + probeCandidate s)

instance (s : State) : Decidable (probeMatches s) := by
  unfold probeMatches
  infer_instance

structure ProbeAccess (s : State) : Prop where
  tableRead : s.mem.canRead (hashSlot s) 2 = true
  tableWrite : s.mem.canWrite (hashSlot s) 2 = true
  nextRead : (probeMemory s).canRead (s.readReg64 .x3 + nextProbe s) 4 = true
  currentRead : (probeMemory s).canRead (s.readReg64 .x3 + s.readReg64 .x14) 4 = true
  candidateRead : (probeMemory s).canRead (s.readReg64 .x3 + probeCandidate s) 4 = true

private theorem regSame {s st : State} (regs : st.regs = s.regs) (i : BitVec 5) :
    st.readReg64 (.gpr i) = s.readReg64 (.gpr i) := by
  simp only [State.readReg64, regs]

/-- An in-range linked search probe advances its skip counters, updates
the selected scratch-table entry, hashes the next position, and branches
according to equality of the current and candidate words. -/
theorem probe_iteration {base : Addr} {s : State}
    (loaded : HasImage base s.mem) (running : s.status = .Running)
    (pc : s.pc = base + 112#64) (inRange : (nextProbe s).toNat ≤ (s.readReg64 .x8).toNat)
    (multiplier : s.readReg32 .x12 = hashMultiplier)
    (shift : (s.readReg32 .x6).toNat < 32)
    (access : ProbeAccess s)
    (outside : OutsideCode base (hashSlot s))
    (outsideNext : OutsideCode base (hashSlot s + 1#64)) :
    ∃ st, CountedSteps base s st 15 ∧ st.status = .Running ∧ st.mem = probeMemory s ∧
      st.readReg64 .x10 = s.readReg64 .x14 ∧ st.readReg64 .x14 = nextProbe s ∧
      st.readReg64 .x13 = s.readReg64 .x13 + (s.readReg64 .x13 >>> 5) ∧
      st.readReg64 .x15 = probeCandidate s ∧
      st.readReg64 .x11 = (hashIndex ((probeMemory s).read32 (s.readReg64 .x3 + nextProbe s))
        (s.readReg32 .x6).toNat).zeroExtend 64 ∧ ProbeFrame s st ∧
      st.pc = (if probeMatches s then base + 172#64 else base + 112#64) := by
  obtain ⟨advanced, a, advancedPC, advancedMem, advancedRun, activeA, _, nextA, skipA, limitA,
    frameA, hashA⟩ := search_advance loaded running pc
  have advancedImage : HasImage base advanced.mem := by rwa [advancedMem]
  have nextAV : advanced.readReg64 .x14 = nextProbe s := nextA
  obtain ⟨guarded, b, guardMem, guardRun, guardRegs, guardPC⟩ :=
    search_guard advancedImage advancedRun advancedPC
  have guardImage : HasImage base guarded.mem := by rwa [guardMem]
  have valid : ¬(advanced.readReg64 .x8).toNat < (advanced.readReg64 .x14).toNat := by
    rw [limitA, nextAV]
    omega
  rw [ite_eq_right valid] at guardPC
  have frameU := frameA.trans (ProbeFrame.ofRegisters guardRegs)
  have table : hashSlot guarded = hashSlot s := by
    unfold hashSlot hashSlotWith
    have kept : guarded.readReg64 .x11 = advanced.readReg64 .x11 := regSame guardRegs _
    rw [frameU.scratch, kept, hashA]
  have currentBefore : guarded.readReg64 .x10 = s.readReg64 .x14 :=
    (regSame guardRegs _).trans activeA
  have nextBefore : guarded.readReg64 .x14 = nextProbe s :=
    (regSame guardRegs _).trans nextAV
  have skipBefore : guarded.readReg64 .x13 = s.readReg64 .x13 + (s.readReg64 .x13 >>> 5) :=
    (regSame guardRegs _).trans skipA
  have baseMemory := guardMem.trans advancedMem
  have updated : updateCandidateTable guarded = probeMemory s := by
    change guarded.mem.write16 (hashSlot guarded) ((guarded.readReg64 .x10).truncate 16) =
      s.mem.write16 (hashSlot s) ((s.readReg64 .x14).truncate 16)
    rw [baseMemory, table, currentBefore]
  obtain ⟨probed, c, probedPC, probedMem, probedRun, candidate, currC, nextC, skipC, frameC⟩ :=
    candidate_probe guardImage guardRun guardPC (by rw [baseMemory, table]; exact access.tableRead)
      (by rw [baseMemory, table]; exact access.tableWrite)
  have probeImage : HasImage base probed.mem := by
    rw [probedMem]
    exact candidate_update_preserves_image guardImage (by rwa [table]) (by rwa [table])
  rw [updated] at probedMem
  rw [baseMemory, table] at candidate
  rw [currentBefore] at currC
  rw [nextBefore] at nextC
  rw [skipBefore] at skipC
  have frameV := frameU.trans frameC
  have probeMultiplier : probed.readReg32 .x12 = hashMultiplier := by
    change (probed.readReg64 .x12).truncate 32 = _
    rw [frameV.multiplier]
    exact multiplier
  have realShift : probed.readReg32 .x6 = s.readReg32 .x6 := by
    change (probed.readReg64 .x6).truncate 32 = (s.readReg64 .x6).truncate 32
    rw [frameV.shift]
  obtain ⟨hashed, d, hashedPC, hashedMem, hashedRun, hashD, currD, skipD, nextD, candidateD, frameD⟩ :=
    next_hash_steps probeImage probedRun probedPC (by rw [probedMem, frameV.source, nextC]; exact access.nextRead)
      probeMultiplier (by rwa [realShift])
  have hashedImage : HasImage base hashed.mem := by rwa [hashedMem]
  have frameW := frameV.trans frameD
  rw [probedMem] at hashedMem hashD
  rw [frameV.source, nextC, realShift] at hashD
  rw [currC] at currD
  rw [skipC] at skipD
  rw [nextC] at nextD
  rw [candidate] at candidateD
  obtain ⟨st, e, finalMem, finalRun, lastActive, lastCandidate, lastHash, lastSkip, lastNext, lookupFrame,
    finalPC⟩ :=
    candidate_match hashedImage hashedRun hashedPC
      (by rw [activeWordAddress, hashedMem, frameW.source, currD]; exact access.currentRead)
      (by rw [candidateWordAddress, hashedMem, frameW.source, candidateD]; exact access.candidateRead)
  have atNext : st.pc = (if probeMatches s then base + 172#64 else base + 112#64) := by
    rw [finalPC, activeWordAddress, candidateWordAddress, hashedMem, frameW.source, currD, candidateD]
    rfl
  exact ⟨st, a.append (b.append (c.append (d.append e))), finalRun,
    finalMem.trans hashedMem, lastActive.trans currD, lastNext.trans nextD, lastSkip.trans skipD,
    lastCandidate.trans candidateD, lastHash.trans hashD, frameW.trans lookupFrame, atNext⟩

end Snappy.CompressBlock.ARM64

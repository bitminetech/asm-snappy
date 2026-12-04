import SnappyProofs.CompressBlock.ARM64Resume
import SnappyProofs.CompressBlock.ARM64Candidate

namespace Snappy.CompressBlock.ARM64
open Arm64

def previousWindow (s : State) : Addr := s.mem.read64 (resumeWindow s)

def previousHash (s : State) : Addr :=
  (hashIndex ((previousWindow s).truncate 32) (s.readReg32 .x6).toNat).zeroExtend 64

def currentWindow (s : State) : Addr := previousWindow s >>> 8

def currentHash (s : State) : Addr :=
  (hashIndex ((currentWindow s).truncate 32) (s.readReg32 .x6).toNat).zeroExtend 64

def previousSlot (s : State) : Addr := s.readReg64 .x1 + (previousHash s <<< 1)
def currentSlot (s : State) : Addr := s.readReg64 .x1 + (currentHash s <<< 1)

def previousStore (s : State) : Memory :=
  s.mem.write16 (previousSlot s) ((s.readReg64 .x10 - 1).truncate 16)

def resumeCandidate (s : State) : Addr :=
  ((previousStore s).read16 (currentSlot s)).zeroExtend 64

def resumeMemory (s : State) : Memory :=
  (previousStore s).write16 (currentSlot s) ((s.readReg64 .x10).truncate 16)

def resumeMatches (s : State) : Prop :=
  (resumeMemory s).read32 (s.readReg64 .x3 + resumeCandidate s) = (currentWindow s).truncate 32

instance (s : State) : Decidable (resumeMatches s) := by
  unfold resumeMatches
  infer_instance

def resumeNextHash (s : State) : Addr :=
  (hashIndex (((currentWindow s) >>> 8).truncate 32) (s.readReg32 .x6).toNat).zeroExtend 64

structure ResumeAccess (base : Addr) (s : State) : Prop where
  window : s.mem.canRead (resumeWindow s) 8 = true
  previousWritable : s.mem.canWrite (previousSlot s) 2 = true
  currentReadable : (previousStore s).canRead (currentSlot s) 2 = true
  currentWritable : (previousStore s).canWrite (currentSlot s) 2 = true
  candidate : (resumeMemory s).canRead (s.readReg64 .x3 + resumeCandidate s) 4 = true
  previousCode : OutsideCode base (previousSlot s)
  previousCodeNext : OutsideCode base (previousSlot s + 1#64)
  currentCode : OutsideCode base (currentSlot s)
  currentCodeNext : OutsideCode base (currentSlot s + 1#64)

theorem half_image {base dest : Addr} {m : Memory} {value : BitVec 16}
    (loaded : HasImage base m) (first : OutsideCode base dest) (next : OutsideCode base (dest + 1#64)) :
    HasImage base (m.write16 dest value) := by
  unfold Memory.write16
  exact write_byte_preserves_image (write_byte_preserves_image loaded (by rwa [BitVec.add_zero])) next

private theorem ProbeFrame.hash_shift {s st : State} (frame : ProbeFrame s st) :
    st.readReg32 .x6 = s.readReg32 .x6 := by
  change (st.readReg64 .x6).truncate 32 = (s.readReg64 .x6).truncate 32
  rw [frame.shift]

private theorem ProbeFrame.hash_mul {s st : State} (frame : ProbeFrame s st) :
    st.readReg32 .x12 = s.readReg32 .x12 := by
  change (st.readReg64 .x12).truncate 32 = (s.readReg64 .x12).truncate 32
  rw [frame.multiplier]

/-- The actual post-copy re-probe hashes the two positions in the
loaded window, updates their slots in order, and either begins an
immediate match or restarts the scan with the following hash. -/
theorem resume_probe {base : Addr} {s : State} (loaded : HasImage base s.mem)
    (running : s.status = .Running) (pc : s.pc = base + 476#64)
    (mul : s.readReg32 .x12 = hashMultiplier) (shift : (s.readReg32 .x6).toNat < 32)
    (access : ResumeAccess base s) :
    ∃ st, Within base s st 19 ∧ st.mem = resumeMemory s ∧ st.status = .Running ∧ ProbeFrame s st ∧
      ((resumeMatches s ∧ st.pc = base + 288#64 ∧ st.readReg64 .x10 = s.readReg64 .x10 ∧
          st.readReg64 .x15 = resumeCandidate s) ∨
        (¬resumeMatches s ∧ st.pc = base + 104#64 ∧ st.readReg64 .x10 = s.readReg64 .x10 + 1 ∧
          st.readReg64 .x11 = resumeNextHash s)) := by
  obtain ⟨window, a, pcA, memA, runA, dataA, currentA, frameA⟩ :=
    resume_load loaded running pc access.window
  have imageA : HasImage base window.mem := by rwa [memA]
  obtain ⟨former, b, pcB, memB, runB, currentB, dataB, localB, hashB⟩ :=
    resume_hash imageA runA (.inl pcA) (frameA.hash_mul.trans mul) (by rwa [frameA.hash_shift])
  have frameB := frameA.trans localB
  have initialPC : former.pc = base + 492#64 := by rw [pcB, pcA, BitVec.add_assoc]; rfl
  have initialMem := memB.trans memA
  have initialCurrent := currentB.trans currentA
  have initialData : former.readReg64 .x16 = previousWindow s := dataB.trans dataA
  have initialHash : former.readReg64 .x17 = previousHash s := by
    change _ = (hashIndex ((previousWindow s).truncate 32) (s.readReg32 .x6).toNat).zeroExtend 64
    rw [hashB, frameA.hash_shift]
    change (hashIndex ((window.readReg64 .x16).truncate 32) (s.readReg32 .x6).toNat).zeroExtend 64 = _
    rw [dataA]
    rfl
  have slotB : resumeSlot former = previousSlot s := by
    unfold resumeSlot previousSlot
    rw [frameB.scratch, initialHash]
  have imageB : HasImage base former.mem := by rwa [initialMem]
  obtain ⟨written, c, pcC, memC, runC, currentC, dataC, localC⟩ :=
    resume_store_prior imageB runB initialPC (by rw [initialMem, slotB]; exact access.previousWritable)
  have contextC := frameB.trans localC
  have memFirst : written.mem = previousStore s := by
    rw [memC, initialMem, slotB, initialCurrent]
    rfl
  have imageC : HasImage base written.mem := by
    rw [memFirst]
    exact half_image loaded access.previousCode access.previousCodeNext
  obtain ⟨shifted, d, pcD, memD, runD, currentD, dataD, localD⟩ :=
    resume_shift_window imageC runC (.inl pcC)
  have contextD := contextC.trans localD
  have nextPC : shifted.pc = base + 504#64 := by rw [pcD, pcC, BitVec.add_assoc]; rfl
  have memShift := memD.trans memFirst
  have dataShift : shifted.readReg64 .x16 = currentWindow s := by
    rw [dataD, dataC, initialData]
    rfl
  have imageD : HasImage base shifted.mem := by rwa [memD]
  obtain ⟨latter, e, pcE, memE, runE, currentE, dataE, localE, hashE⟩ :=
    resume_hash imageD runD (.inr nextPC)
      (contextD.hash_mul.trans mul) (by rwa [contextD.hash_shift])
  have contextE := contextD.trans localE
  have slotE : hashSlotWith latter .x17 = currentSlot s := by
    unfold hashSlotWith currentSlot currentHash
    rw [contextE.scratch, hashE, contextD.hash_shift]
    change s.readReg64 .x1 + ((hashIndex ((shifted.readReg64 .x16).truncate 32)
      (s.readReg32 .x6).toNat).zeroExtend 64 <<< 1) = _
    rw [dataShift]
  have reProbePC : latter.pc = base + 512#64 := by rw [pcE, nextPC, BitVec.add_assoc]; rfl
  have memLatter := memE.trans memShift
  have currentLatter := currentE.trans (currentD.trans (currentC.trans initialCurrent))
  have imageE : HasImage base latter.mem := by rwa [memE]
  obtain ⟨probed, f, pcF, memF, runF, found, currentF, dataF, localF⟩ :=
    next_candidate_probe imageE runE reProbePC
      (by rw [memLatter, slotE]; exact access.currentReadable)
      (by rw [memLatter, slotE]; exact access.currentWritable)
  have contextF := contextE.trans localF
  have stateMem : probed.mem = resumeMemory s := by
    rw [memF]
    unfold updateCandidateTableWith resumeMemory
    rw [memLatter, slotE, currentLatter]
  have stateWord : probed.readReg64 .x16 = currentWindow s := dataF.trans (dataE.trans dataShift)
  have stateCandidate : probed.readReg64 .x15 = resumeCandidate s := by rw [found, memLatter, slotE]; rfl
  have imageF : HasImage base probed.mem := by
    rw [stateMem]
    exact half_image (half_image loaded access.previousCode access.previousCodeNext)
      access.currentCode access.currentCodeNext
  obtain ⟨tested, g, memG, runG, currentG, wordG, candidateG, localG, pcG⟩ :=
    resume_compare imageF runF pcF
      (by rw [candidateWordAddress, stateMem, contextF.source, stateCandidate]; exact access.candidate)
  have contextG := contextF.trans localG
  have finalMem := memG.trans stateMem
  have finalCurrent := currentG.trans (currentF.trans currentLatter)
  have finalWord := wordG.trans stateWord
  have headSteps := a.append (b.append (c.append (d.append (e.append (f.append g)))))
  have agrees : tested.pc = if resumeMatches s then base + 288#64 else base + 532#64 := by
    rw [pcG, candidateWordAddress, stateMem, contextF.source, stateCandidate]
    change (if (resumeMemory s).read32 (s.readReg64 .x3 + resumeCandidate s) =
      (probed.readReg64 .x16).truncate 32 then _ else _) = _
    rw [stateWord]
    rfl
  by_cases matched : resumeMatches s
  · rw [ite_eq_left matched] at agrees
    exact ⟨tested, headSteps.within.weaken (by decide), finalMem, runG, contextG,
      Or.inl ⟨matched, agrees, finalCurrent, candidateG.trans stateCandidate⟩⟩
  · rw [ite_eq_right matched] at agrees
    have imageG : HasImage base tested.mem := by rwa [memG]
    obtain ⟨newWord, h, pcH, memH, runH, currentH, wordH, localH⟩ :=
      resume_shift_window imageG runG (.inr agrees)
    have freshPC : newWord.pc = base + 536#64 := by rw [pcH, agrees, BitVec.add_assoc]; rfl
    have contextH := contextG.trans localH
    have imageH : HasImage base newWord.mem := by rwa [memH]
    obtain ⟨final, i, memI, runI, currentI, localI, hashI, pcI⟩ :=
      resume_mismatch imageH runH freshPC (contextH.hash_mul.trans mul) (by rwa [contextH.hash_shift])
    have posEq : final.readReg64 .x10 = s.readReg64 .x10 + 1 := by rw [currentI, currentH, finalCurrent]
    have hashEq : final.readReg64 .x11 = resumeNextHash s := by
      rw [hashI, contextH.hash_shift]
      change (hashIndex ((newWord.readReg64 .x16).truncate 32) (s.readReg32 .x6).toNat).zeroExtend 64 = _
      rw [wordH, finalWord]
      rfl
    exact ⟨final, (headSteps.append (h.append i)).within, memI.trans (memH.trans finalMem),
      runI, contextH.trans localI, Or.inr ⟨matched, pcI, posEq, hashEq⟩⟩

end Snappy.CompressBlock.ARM64

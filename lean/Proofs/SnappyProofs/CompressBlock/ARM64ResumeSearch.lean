import SnappyProofs.CompressBlock.ARM64ResumeLayout
import SnappyProofs.CompressBlock.ARM64SearchLoop
import SnappyProofs.CompressBlock.WindowBytes
import SnappyProofs.ARM64Memory

namespace Snappy.CompressBlock.ARM64
open Arm64

private theorem ProbeFrame.hash_shift {s st : State} (frame : ProbeFrame s st) :
    st.readReg32 .x6 = s.readReg32 .x6 := by
  change (st.readReg64 .x6).truncate 32 = (s.readReg64 .x6).truncate 32
  rw [frame.shift]

private theorem ProbeFrame.hash_mul {s st : State} (frame : ProbeFrame s st) :
    st.readReg32 .x12 = s.readReg32 .x12 := by
  change (st.readReg64 .x12).truncate 32 = (s.readReg64 .x12).truncate 32
  rw [frame.multiplier]

private theorem current_word_from_window (s : State) :
    (currentWindow s).truncate 32 = s.mem.read32 (s.readReg64 .x3 + s.readReg64 .x10) := by
  change ((s.mem.read64 (resumeWindow s)) >>> (8 * 1)).truncate 32 = _
  rw [read32_window _ _ 1 (by decide)]
  unfold resumeWindow
  congr 1
  rw [BitVec.add_assoc]
  exact congrArg (fun p => s.readReg64 .x3 + p) (BitVec.sub_add_cancel (s.readReg64 .x10) 1#64)

private theorem resume_source_word {base : Addr} {s : State} {slots i : Nat}
    (layout : ProbeLayout base s.mem (s.readReg64 .x3) (s.readReg64 .x1) (s.readReg64 .x4).toNat slots)
    (oldHash : (previousHash s).toNat < slots) (freshHash : (currentHash s).toNat < slots)
    (fit : i + 4 ≤ (s.readReg64 .x4).toNat) :
    (resumeMemory s).read32 (s.readReg64 .x3 + BitVec.ofNat 64 i) =
      s.mem.read32 (s.readReg64 .x3 + BitVec.ofNat 64 i) := by
  have oldSlot : previousSlot s = slotAddress (s.readReg64 .x1) (previousHash s).toNat := rfl
  have newSlot : currentSlot s = slotAddress (s.readReg64 .x1) (currentHash s).toNat := rfl
  have a : ProbeLayout base (previousStore s) (s.readReg64 .x3) (s.readReg64 .x1) (s.readReg64 .x4).toNat slots :=
    layout.afterHalf _ _
  apply SnappyProofs.ARM64Memory.read32_eq_of_cells
  intro j inWord
  rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat]
  have first := layout.source_afterHalf oldHash ((s.readReg64 .x10 - 1).truncate 16)
    (i + j) (by omega)
  have second := a.source_afterHalf freshHash ((s.readReg64 .x10).truncate 16)
    (i + j) (by omega)
  rw [← oldSlot] at first
  rw [← newSlot] at second
  exact second.trans first

theorem restart_miss {base : Addr} {s st : State} {level : Nat}
    (progress : Within base s st 19) (live : st.status = .Running)
    (context : ProbeFrame s st) (image : HasImage base st.mem)
    (missPC : st.pc = base + 104#64) (current : st.readReg64 .x10 = s.readReg64 .x10 + 1)
    (levelFits : level ≤ 6) (shift : (s.readReg32 .x6).toNat = tableShift level)
    (mul : s.readReg32 .x12 = hashMultiplier)
    (atPending : s.readReg64 .x9 = s.readReg64 .x10)
    (bounded : (s.readReg64 .x4).toNat ≤ 65536)
    (margin : (s.readReg64 .x8).toNat = (s.readReg64 .x4).toNat - 15)
    (beforeMargin : (s.readReg64 .x10).toNat < (s.readReg64 .x8).toNat)
    (newHash : (st.readReg64 .x11).toNat < tableCapacity level)
    (newLayout : ProbeLayout base st.mem (s.readReg64 .x3) (s.readReg64 .x1)
      (s.readReg64 .x4).toNat (tableCapacity level))
    (newTable : PriorTable st.mem (s.readReg64 .x1) (tableCapacity level)
      ((s.readReg64 .x10).toNat + 1))
    (frame : OutsideTableFrame (tableCapacity level) (s.readReg64 .x1) s.mem st.mem) :
    ∃ st, Within base s st (27 + 15 * (s.readReg64 .x4).toNat) ∧ st.status = .Running ∧ ProbeFrame s st ∧
      HasImage base st.mem ∧ ProbeLayout base st.mem (s.readReg64 .x3) (s.readReg64 .x1)
        (s.readReg64 .x4).toNat (tableCapacity level) ∧
      OutsideTableFrame (tableCapacity level) (s.readReg64 .x1) s.mem st.mem ∧
      (st.pc = base + 0x228#64 ∨
       ((st.pc = base + 172#64 ∧ (s.readReg64 .x9).toNat < (st.readReg64 .x10).toNat) ∨
          (st.pc = base + 288#64 ∧ s.readReg64 .x9 = st.readReg64 .x10)) ∧
         PriorTable st.mem (s.readReg64 .x1) (tableCapacity level) ((st.readReg64 .x10).toNat + 1) ∧
         (st.readReg64 .x15).toNat < (st.readReg64 .x10).toNat ∧
         (st.readReg64 .x10).toNat + 4 ≤ (s.readReg64 .x4).toNat ∧
         st.mem.read32 (s.readReg64 .x3 + st.readReg64 .x10) =
           st.mem.read32 (s.readReg64 .x3 + st.readReg64 .x15)) := by
  obtain ⟨search, prep, scanPC, scanMem, scanRun, skip, position, scanHash, scanContext⟩ :=
    search_setup image live missPC
  have context' := context.trans scanContext
  have readyImage : HasImage base search.mem := by rwa [scanMem]
  have readySize : (search.readReg64 .x4).toNat ≤ 65536 := by rwa [context'.length]
  have readyNext : (search.readReg64 .x14).toNat = (s.readReg64 .x10).toNat + 1 := by
    rw [position, current, BitVec.toNat_add]
    change ((s.readReg64 .x10).toNat + 1) % 2 ^ 64 = _
    omega
  have readyFits : (search.readReg64 .x14).toNat ≤ (search.readReg64 .x4).toNat := by
    rw [readyNext, context'.length]
    omega
  have readyMargin : (search.readReg64 .x8).toNat = (search.readReg64 .x4).toNat - 15 := by
    rwa [context'.limit, context'.length]
  have readyShape : SearchCursor (search.readReg64 .x14).toNat (search.readReg64 .x13).toNat := by
    rw [readyNext, skip]
    exact SearchCursor.start (by omega)
  have readyShift : (search.readReg32 .x6).toNat = tableShift level := by
    rwa [context'.hash_shift]
  have readyMul : search.readReg32 .x12 = hashMultiplier := by rwa [context'.hash_mul]
  have readyHash : (search.readReg64 .x11).toNat < tableCapacity level := by
    rw [scanHash]
    exact newHash
  have readyLayout : ProbeLayout base search.mem (search.readReg64 .x3) (search.readReg64 .x1)
      (search.readReg64 .x4).toNat (tableCapacity level) := by
    rw [scanMem, context'.source, context'.scratch, context'.length]
    exact newLayout
  have readyTable : PriorTable search.mem (search.readReg64 .x1) (tableCapacity level)
      (search.readReg64 .x14).toNat := by
    rw [scanMem, context'.scratch, readyNext]
    exact newTable
  have readyPending : (search.readReg64 .x9).toNat < (search.readReg64 .x14).toNat := by
    rw [context'.emitStart, atPending, readyNext]
    omega
  obtain ⟨final, scan, finalRun, endContext, endImage, endLayout, endFrame, outcome⟩ :=
    search_loop readyImage scanRun scanPC levelFits readySize readyFits readyPending readyMargin readyShape
      readyShift readyMul readyHash readyLayout readyTable
  rw [context'.source, context'.scratch, context'.length] at endLayout
  rw [context'.scratch, scanMem] at endFrame
  have count := progress.append (prep.within.append scan)
  rw [context'.length] at count
  refine ⟨final, count.weaken (by omega), finalRun, context'.trans endContext, endImage,
    endLayout, frame.trans endFrame, ?_⟩
  rcases outcome with tail | ⟨matchPC, newer, priorTable, before, fits, same⟩
  · exact Or.inl tail
  · rw [context'.emitStart] at newer
    rw [context'.scratch] at priorTable
    rw [context'.length] at fits
    rw [context'.source] at same
    exact Or.inr ⟨Or.inl ⟨matchPC, newer⟩, priorTable, before, fits, same⟩

theorem restart_hit {base : Addr} {s st : State} {level : Nat}
    (progress : Within base s st 19) (live : st.status = .Running)
    (context : ProbeFrame s st) (image : HasImage base st.mem)
    (matched : resumeMatches s) (matchPC : st.pc = base + 288#64)
    (current : st.readReg64 .x10 = s.readReg64 .x10)
    (candidate : st.readReg64 .x15 = resumeCandidate s)
    (atPending : s.readReg64 .x9 = s.readReg64 .x10)
    (_bounded : (s.readReg64 .x4).toNat ≤ 65536)
    (margin : (s.readReg64 .x8).toNat = (s.readReg64 .x4).toNat - 15)
    (beforeMargin : (s.readReg64 .x10).toNat < (s.readReg64 .x8).toNat)
    (layout : ProbeLayout base s.mem (s.readReg64 .x3) (s.readReg64 .x1)
      (s.readReg64 .x4).toNat (tableCapacity level))
    (oldHash : (previousHash s).toNat < tableCapacity level)
    (freshHash : (currentHash s).toNat < tableCapacity level)
    (mem : st.mem = resumeMemory s)
    (prior : (resumeCandidate s).toNat < (s.readReg64 .x10).toNat)
    (newLayout : ProbeLayout base (resumeMemory s) (s.readReg64 .x3) (s.readReg64 .x1)
      (s.readReg64 .x4).toNat (tableCapacity level))
    (newTable : PriorTable (resumeMemory s) (s.readReg64 .x1) (tableCapacity level)
      ((s.readReg64 .x10).toNat + 1))
    (frame : OutsideTableFrame (tableCapacity level) (s.readReg64 .x1) s.mem st.mem) :
    ∃ out, Within base s out (27 + 15 * (s.readReg64 .x4).toNat) ∧ out.status = .Running ∧ ProbeFrame s out ∧
      HasImage base out.mem ∧ ProbeLayout base out.mem (s.readReg64 .x3) (s.readReg64 .x1)
        (s.readReg64 .x4).toNat (tableCapacity level) ∧
      OutsideTableFrame (tableCapacity level) (s.readReg64 .x1) s.mem out.mem ∧
      (out.pc = base + 0x228#64 ∨
       ((out.pc = base + 172#64 ∧ (s.readReg64 .x9).toNat < (out.readReg64 .x10).toNat) ∨
          (out.pc = base + 288#64 ∧ s.readReg64 .x9 = out.readReg64 .x10)) ∧
         PriorTable out.mem (s.readReg64 .x1) (tableCapacity level) ((out.readReg64 .x10).toNat + 1) ∧
         (out.readReg64 .x15).toNat < (out.readReg64 .x10).toNat ∧
         (out.readReg64 .x10).toNat + 4 ≤ (s.readReg64 .x4).toNat ∧
         out.mem.read32 (s.readReg64 .x3 + out.readReg64 .x10) =
           out.mem.read32 (s.readReg64 .x3 + out.readReg64 .x15)) := by
  have atCurrent : (s.readReg64 .x10).toNat + 4 ≤ (s.readReg64 .x4).toNat := by omega
  have tableAtMatch : PriorTable st.mem (s.readReg64 .x1) (tableCapacity level)
      ((st.readReg64 .x10).toNat + 1) := by rw [mem, current]; exact newTable
  have layoutAtMatch : ProbeLayout base st.mem (s.readReg64 .x3) (s.readReg64 .x1)
      (s.readReg64 .x4).toNat (tableCapacity level) := by rw [mem]; exact newLayout
  refine ⟨st, progress.weaken (by omega), live, context, image, layoutAtMatch, frame,
    Or.inr ⟨Or.inr ⟨matchPC, atPending.trans current.symm⟩, tableAtMatch, ?_, ?_, ?_⟩⟩
  · rw [current, candidate]
    exact prior
  · rwa [current]
  · have frame := resume_source_word layout oldHash freshHash atCurrent
    simp only [BitVec.ofNat_toNat, BitVec.setWidth_eq] at frame
    rw [mem, current, candidate, frame, ← current_word_from_window]
    exact matched.symm

private theorem resume_image_frame {base : Addr} {s : State} {level : Nat}
    (loaded : HasImage base s.mem) (levelFits : level ≤ 6)
    (shift : (s.readReg32 .x6).toNat = tableShift level) (grant : ResumeAccess base s) :
    (previousHash s).toNat < tableCapacity level ∧ (currentHash s).toNat < tableCapacity level ∧
      HasImage base (resumeMemory s) ∧
      OutsideTableFrame (tableCapacity level) (s.readReg64 .x1) s.mem (resumeMemory s) := by
  have oldHash : (previousHash s).toNat < tableCapacity level := by
    unfold previousHash
    rw [BitVec.toNat_setWidth_of_le (by decide : 32 ≤ 64), shift]
    exact hashIndex_bounded _ levelFits
  have freshHash : (currentHash s).toNat < tableCapacity level := by
    unfold currentHash
    rw [BitVec.toNat_setWidth_of_le (by decide : 32 ≤ 64), shift]
    exact hashIndex_bounded _ levelFits
  have oldImage : HasImage base (previousStore s) :=
    half_image (value := (s.readReg64 .x10 - 1).truncate 16) loaded
      grant.previousCode grant.previousCodeNext
  have image : HasImage base (resumeMemory s) :=
    half_image (value := (s.readReg64 .x10).truncate 16) oldImage
      grant.currentCode grant.currentCodeNext
  have frame : OutsideTableFrame (tableCapacity level) (s.readReg64 .x1) s.mem (resumeMemory s) := by
    intro loc away
    have a : previousSlot s = slotAddress (s.readReg64 .x1) (previousHash s).toNat := rfl
    have b : currentSlot s = slotAddress (s.readReg64 .x1) (currentHash s).toNat := rfl
    have former : ∀ k < 2, loc ≠ previousSlot s + BitVec.ofNat 64 k := by
      rw [a]
      exact away _ oldHash
    have latter : ∀ k < 2, loc ≠ currentSlot s + BitVec.ofNat 64 k := by
      rw [b]
      exact away _ freshHash
    have first : (previousStore s).cells loc = s.mem.cells loc :=
      write_half_outside s.mem (previousSlot s) loc ((s.readReg64 .x10 - 1).truncate 16) former
    have second : (resumeMemory s).cells loc = (previousStore s).cells loc :=
      write_half_outside (previousStore s) (currentSlot s) loc ((s.readReg64 .x10).truncate 16) latter
    exact second.trans first
  exact ⟨oldHash, freshHash, image, frame⟩

set_option maxRecDepth 32768 in
/-- After an output copy, the re-probe either provides a proved immediate
match or restarts the verified skip scan. -/
theorem restart_search {base : Addr} {s : State} {level : Nat}
    (loaded : HasImage base s.mem) (running : s.status = .Running) (pc : s.pc = base + 476#64)
    (levelFits : level ≤ 6) (shift : (s.readReg32 .x6).toNat = tableShift level)
    (mul : s.readReg32 .x12 = hashMultiplier)
    (positive : 0 < (s.readReg64 .x10).toNat) (atPending : s.readReg64 .x9 = s.readReg64 .x10)
    (bounded : (s.readReg64 .x4).toNat ≤ 65536)
    (margin : (s.readReg64 .x8).toNat = (s.readReg64 .x4).toNat - 15)
    (beforeMargin : (s.readReg64 .x10).toNat < (s.readReg64 .x8).toNat)
    (windowRead : s.mem.canRead (resumeWindow s) 8 = true)
    (layout : ProbeLayout base s.mem (s.readReg64 .x3) (s.readReg64 .x1)
      (s.readReg64 .x4).toNat (tableCapacity level))
    (table : PriorTable s.mem (s.readReg64 .x1) (tableCapacity level) (s.readReg64 .x10).toNat) :
    ∃ st, Within base s st (27 + 15 * (s.readReg64 .x4).toNat) ∧ st.status = .Running ∧ ProbeFrame s st ∧
      HasImage base st.mem ∧ ProbeLayout base st.mem (s.readReg64 .x3) (s.readReg64 .x1)
        (s.readReg64 .x4).toNat (tableCapacity level) ∧
      OutsideTableFrame (tableCapacity level) (s.readReg64 .x1) s.mem st.mem ∧
      (st.pc = base + 0x228#64 ∨
       ((st.pc = base + 172#64 ∧ (s.readReg64 .x9).toNat < (st.readReg64 .x10).toNat) ∨
          (st.pc = base + 288#64 ∧ s.readReg64 .x9 = st.readReg64 .x10)) ∧
         PriorTable st.mem (s.readReg64 .x1) (tableCapacity level) ((st.readReg64 .x10).toNat + 1) ∧
         (st.readReg64 .x15).toNat < (st.readReg64 .x10).toNat ∧
         (st.readReg64 .x10).toNat + 4 ≤ (s.readReg64 .x4).toNat ∧
         st.mem.read32 (s.readReg64 .x3 + st.readReg64 .x10) =
           st.mem.read32 (s.readReg64 .x3 + st.readReg64 .x15)) := by
  have ⟨grant, prior, newTable, newLayout, newHash⟩ :=
    resume_layout levelFits shift positive bounded (by omega) windowRead layout table
  have shiftFit : (s.readReg32 .x6).toNat < 32 := by rw [shift]; unfold tableShift; omega
  obtain ⟨st, progress, mem, live, context, result⟩ := resume_probe loaded running pc mul shiftFit grant
  obtain ⟨oldHash, freshHash, image, frame⟩ := resume_image_frame loaded levelFits shift grant
  rw [← mem] at image frame
  rcases result with ⟨matched, matchPC, current, candidate⟩ | ⟨_, missPC, current, hash⟩
  · exact restart_hit progress live context image matched matchPC current candidate atPending
      bounded margin beforeMargin layout oldHash freshHash mem prior newLayout newTable frame
  · apply restart_miss progress live context image missPC current levelFits shift mul atPending
      bounded margin beforeMargin ?_ ?_ ?_ frame
    · rw [hash]
      exact newHash
    · rwa [mem]
    · rwa [mem]

end Snappy.CompressBlock.ARM64

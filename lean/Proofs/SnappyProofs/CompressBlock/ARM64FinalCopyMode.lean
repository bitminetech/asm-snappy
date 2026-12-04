import SnappyProofs.CompressBlock.ARM64FinalCopy
import SnappyProofs.CompressBlock.ARM64CopySplit

namespace Snappy.CompressBlock.ARM64
open Arm64

private theorem regSame {s st : State} (regs : st.regs = s.regs) (i : BitVec 5) :
    st.readReg64 (.gpr i) = s.readReg64 (.gpr i) := by
  simp only [State.readReg64, regs]

def shortCopy (offset length : Addr) : Prop :=
  length.toNat < 12 ∧ offset.toNat < 2048

instance (offset length : Addr) : Decidable (shortCopy offset length) := by
  unfold shortCopy
  infer_instance

/-- Choose the final two-byte form exactly when both the remaining
length and the offset fit. Otherwise choose the three-byte form. -/
theorem final_copy_mode {base : Addr} {s : State} (loaded : HasImage base s.mem)
    (running : s.status = .Running) (pc : s.pc = base + 396#64) :
    ∃ st, EmitWithin base s st 4 ∧ st.mem = s.mem ∧ st.regs = s.regs ∧ st.status = .Running ∧
      st.pc = if shortCopy (s.readReg64 .x16) (s.readReg64 .x17) then base + 412#64 else base + 444#64 := by
  obtain ⟨lenSt, checkLen, lenMem, lenRun, lenRegs, lenPC⟩ := copy_guard .shortLength loaded running pc
  by_cases long : 12 ≤ (s.readReg64 .x17).toNat
  · have taken : CopyCheck.shortLength.taken (s.readReg64 CopyCheck.shortLength.reg) := long
    have wide : ¬shortCopy (s.readReg64 .x16) (s.readReg64 .x17) := by
      unfold shortCopy
      omega
    refine ⟨lenSt, checkLen.within.weaken (by decide), lenMem, lenRegs, lenRun, ?_⟩
    rw [ite_eq_right wide, lenPC, ite_eq_left taken, pc, BitVec.add_assoc, BitVec.add_assoc]
    rfl
  · have untaken : ¬CopyCheck.shortLength.taken (s.readReg64 CopyCheck.shortLength.reg) := long
    have offPC : lenSt.pc = base + 404#64 := by
      rw [lenPC, ite_eq_right untaken, pc, BitVec.add_assoc]
      rfl
    have image : HasImage base lenSt.mem := by rwa [lenMem]
    obtain ⟨offSt, checkOff, offMem, offRun, offRegs, afterOff⟩ := copy_guard .shortOffset image lenRun offPC
    have offsetEq : lenSt.readReg64 .x16 = s.readReg64 .x16 := regSame lenRegs _
    by_cases wide : 2048 ≤ (s.readReg64 .x16).toNat
    · have taken : CopyCheck.shortOffset.taken (lenSt.readReg64 CopyCheck.shortOffset.reg) := by
        change 2048 ≤ (lenSt.readReg64 .x16).toNat
        rwa [offsetEq]
      have notShort : ¬shortCopy (s.readReg64 .x16) (s.readReg64 .x17) := by
        unfold shortCopy
        omega
      refine ⟨offSt, (checkLen.append checkOff).within, offMem.trans lenMem, offRegs.trans lenRegs,
        offRun, ?_⟩
      rw [ite_eq_right notShort, afterOff, ite_eq_left taken, offPC, BitVec.add_assoc, BitVec.add_assoc]
      rfl
    · have untaken : ¬CopyCheck.shortOffset.taken (lenSt.readReg64 CopyCheck.shortOffset.reg) := by
        change ¬2048 ≤ (lenSt.readReg64 .x16).toNat
        rwa [offsetEq]
      have isShort : shortCopy (s.readReg64 .x16) (s.readReg64 .x17) := by
        unfold shortCopy
        omega
      refine ⟨offSt, (checkLen.append checkOff).within, offMem.trans lenMem, offRegs.trans lenRegs,
        offRun, ?_⟩
      rw [ite_eq_left isShort, afterOff, ite_eq_right untaken, offPC, BitVec.add_assoc]
      rfl


def finalCopyMemory (m : Memory) (dst offset len : Addr) : Memory :=
  if shortCopy offset len then
    (m.write8 dst ((copyOneTagWord offset len).truncate 8)).write8
      (dst + 1) (offset.truncate 8)
  else
    fixedCopyMemory m dst offset ((copyTwoTagWord len).truncate 8)

def finalCopyCursor (dst offset len : Addr) : Addr :=
  if shortCopy offset len then dst + 2 else dst + 3

private def finishShortCopy : Instr := .b 24

set_option maxRecDepth 4096 in
/-- Select, compute and store the final copy tag, then reach the
common continuation shared by both tag formats. -/
theorem final_copy_steps {base : Addr} {s : State} (loaded : HasImage base s.mem)
    (running : s.status = .Running) (pc : s.pc = base + 396#64)
    (tagWrite : s.mem.canWrite (s.readReg64 .x5) 1 = true)
    (offsetWrite : s.mem.canWrite (s.readReg64 .x5 + 1)
      (if shortCopy (s.readReg64 .x16) (s.readReg64 .x17) then 1 else 2) = true)
    (outsideTag : OutsideCode base (s.readReg64 .x5))
    (outsideNext : OutsideCode base (s.readReg64 .x5 + 1)) :
    ∃ st, EmitWithin base s st 12 ∧ st.pc = base + 464#64 ∧ st.status = .Running ∧
      st.mem = finalCopyMemory s.mem (s.readReg64 .x5) (s.readReg64 .x16) (s.readReg64 .x17) ∧
      st.readReg64 .x5 = finalCopyCursor (s.readReg64 .x5) (s.readReg64 .x16) (s.readReg64 .x17) := by
  obtain ⟨chosen, mode, chooseMem, chooseRegs, chooseRun, choosePC⟩ := final_copy_mode loaded running pc
  have chooseImage : HasImage base chosen.mem := by rwa [chooseMem]
  have chooseDst : chosen.readReg64 .x5 = s.readReg64 .x5 := regSame chooseRegs _
  have chooseOffset : chosen.readReg64 .x16 = s.readReg64 .x16 := regSame chooseRegs _
  have chooseLength : chosen.readReg64 .x17 = s.readReg64 .x17 := regSame chooseRegs _
  by_cases small : shortCopy (s.readReg64 .x16) (s.readReg64 .x17)
  · rw [ite_eq_left small] at offsetWrite choosePC
    obtain ⟨tagged, tag, atStore, tagMem, tagRun, tagValue, tagDst, tagOff⟩ :=
      final_copy_one_tag chooseImage chooseRun choosePC
    rw [chooseMem] at tagMem
    rw [chooseDst] at tagDst
    rw [chooseOffset] at tagOff
    rw [chooseOffset, chooseLength] at tagValue
    have tagImage : HasImage base tagged.mem := by rwa [tagMem]
    obtain ⟨wrote, store, wrotePC, wroteRun, wroteMem, wroteCursor, _, _⟩ :=
      copy_one_stores tagImage tagRun atStore (by rwa [tagMem, tagDst])
        (by rwa [tagMem, tagDst]) (by rwa [tagDst])
    have output : wrote.mem = finalCopyMemory s.mem (s.readReg64 .x5)
        (s.readReg64 .x16) (s.readReg64 .x17) := by
      rw [wroteMem]
      unfold copyOneMemory copyTagMemory finalCopyMemory
      rw [ite_eq_left small, tagMem, tagDst, tagValue, tagOff]
    have wroteImage : HasImage base wrote.mem := by
      rw [output]
      unfold finalCopyMemory
      rw [ite_eq_left small]
      exact write_byte_preserves_image (write_byte_preserves_image loaded outsideTag) outsideNext
    have jumpPC : wrote.pc = base + 440#64 := by
      rw [wrotePC, atStore, BitVec.add_assoc]
      rfl
    let finished := wrote.setPC (base + 464#64)
    have jump := emitAt (s := wrote) (index := ⟨110, by rw [Image.arm64_size]; decide⟩)
      (inst := finishShortCopy) wroteImage wroteRun jumpPC (by decide +kernel)
    have jumpEval : (program base).evalInst finishShortCopy wrote = finished := by
      change wrote.setPC (wrote.pc + 24#64) = _
      rw [jumpPC, BitVec.add_assoc]
      rfl
    rw [jumpEval] at jump
    refine ⟨finished, mode.append ((tag.append (store.append (.step jump (.refl _)))).within),
      rfl, wroteRun, output, ?_⟩
    change wrote.readReg64 .x5 = _
    unfold finalCopyCursor
    rw [ite_eq_left small, wroteCursor, tagDst, BitVec.add_assoc]
    rfl
  · rw [ite_eq_right small] at offsetWrite choosePC
    obtain ⟨tagged, tag, atStore, tagMem, tagRun, tagValue, tagDst, tagOff⟩ :=
      final_copy_two_tag chooseImage chooseRun choosePC
    rw [chooseMem] at tagMem
    rw [chooseDst] at tagDst
    rw [chooseOffset] at tagOff
    rw [chooseLength] at tagValue
    have tagImage : HasImage base tagged.mem := by rwa [tagMem]
    obtain ⟨wrote, store, wrotePC, wroteRun, wroteMem, wroteCursor, _, _⟩ :=
      copy_two_stores tagImage tagRun (.inr (.inr atStore)) (by rwa [tagMem, tagDst])
        (by rwa [tagMem, tagDst]) (by rwa [tagDst])
    refine ⟨wrote, (mode.append ((tag.append store).within)).weaken (by decide), ?_, wroteRun, ?_, ?_⟩
    · rw [wrotePC, atStore, BitVec.add_assoc]
      rfl
    · rw [wroteMem]
      unfold copyTwoMemory copyTagMemory finalCopyMemory fixedCopyMemory
      rw [ite_eq_right small, tagMem, tagDst, tagValue, tagOff]
    · unfold finalCopyCursor
      rw [ite_eq_right small, wroteCursor, tagDst, BitVec.add_assoc]
      rfl

end Snappy.CompressBlock.ARM64

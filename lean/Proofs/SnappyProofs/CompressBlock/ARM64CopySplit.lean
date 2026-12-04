import SnappyProofs.CompressBlock.ARM64CopyGuards
import SnappyProofs.CompressBlock.ARM64CopyStores

namespace Snappy.CompressBlock.ARM64
open Arm64

private def tag64 : Instr := .moveWide .W32 .MOVZ .x0 254 0
private def remove64 : Instr := .addSubImm .W64 .SUB .x17 .x17 64 false
private def loop64 : Instr := .b (-24)

private theorem regSame {s st : State} (regs : st.regs = s.regs) (i : BitVec 5) :
    st.readReg64 (.gpr i) = s.readReg64 (.gpr i) := by
  simp only [State.readReg64, regs]

/-- The byte-level destination image for a copy-two fragment. -/
def fixedCopyMemory (m : Memory) (dst offset : Addr) (tag : BitVec 8) : Memory :=
  (m.write8 dst tag).write16 (dst + 1) (offset.truncate 16)

private theorem fixedCopyImage {base dst offset : Addr} {m : Memory} {tag : BitVec 8}
    (loaded : HasImage base m) (tagOutside : OutsideCode base dst)
    (lowOutside : OutsideCode base (dst + 1#64)) (highOutside : OutsideCode base (dst + 2#64)) :
    HasImage base (fixedCopyMemory m dst offset tag) := by
  unfold fixedCopyMemory Memory.write16
  apply write_byte_preserves_image
  · apply write_byte_preserves_image
    · exact write_byte_preserves_image loaded tagOutside
    · rw [BitVec.add_zero]
      exact lowOutside
  · change OutsideCode base (dst + 1#64 + 1#64)
    rwa [BitVec.add_assoc]

/-- If a match has at least 68 bytes left, the fixed-fragment branch
publishes a 64-byte copy-two while reserving at least four bytes. -/
theorem copy_full_fragment {base : Addr} {s : State} (loaded : HasImage base s.mem)
    (running : s.status = .Running) (pc : s.pc = base + 344#64)
    (large : 68 ≤ (s.readReg64 .x17).toNat)
    (tagWrite : s.mem.canWrite (s.readReg64 .x5) 1 = true)
    (offsetWrite : s.mem.canWrite (s.readReg64 .x5 + 1) 2 = true)
    (outsideTag : OutsideCode base (s.readReg64 .x5))
    (outsideLow : OutsideCode base (s.readReg64 .x5 + 1#64))
    (outsideHigh : OutsideCode base (s.readReg64 .x5 + 2#64)) :
    ∃ st, CountedEmitSteps base s st 7 ∧ st.pc = s.pc ∧ st.status = .Running ∧
      st.mem = fixedCopyMemory s.mem (s.readReg64 .x5) (s.readReg64 .x16) 254 ∧
      st.readReg64 .x5 = s.readReg64 .x5 + 3 ∧
      st.readReg64 .x16 = s.readReg64 .x16 ∧ st.readReg64 .x17 = s.readReg64 .x17 - 64 := by
  obtain ⟨guarded, guard, memA, liveA, regsA, guardPC⟩ :=
    copy_guard .fullFragment loaded running pc
  have afterTest : guarded.pc = base + 352#64 := by
    have take : ¬CopyCheck.fullFragment.taken (s.readReg64 CopyCheck.fullFragment.reg) := by
      change ¬(s.readReg64 .x17).toNat < 68
      omega
    rw [guardPC, ite_eq_right take, pc, BitVec.add_assoc]
    rfl
  have imageA : HasImage base guarded.mem := by rwa [memA]
  let tagged := (guarded.writeReg .W32 .x0 254).advancePC
  have make : EmitStep base guarded tagged :=
    emitAt (s := guarded) (index := ⟨88, by rw [Image.arm64_size]; decide⟩)
      (inst := tag64) imageA liveA afterTest (by decide +kernel)
  have atStore : tagged.pc = base + 356#64 := by
    change guarded.pc + 4#64 = _
    rw [afterTest, BitVec.add_assoc]
    rfl
  have imageTag : HasImage base tagged.mem := imageA
  have tagAddr : tagged.readReg64 .x5 = s.readReg64 .x5 := regSame regsA _
  have tagOffset : tagged.readReg64 .x16 = s.readReg64 .x16 := regSame regsA _
  have tagLen : tagged.readReg64 .x17 = s.readReg64 .x17 := regSame regsA _
  have tagMem : tagged.mem = s.mem := memA
  obtain ⟨wrote, stores, wrotePC, liveW, memW, cursorW, offsetW, lenW⟩ :=
    copy_two_stores imageTag liveA (.inl atStore) (by rwa [tagMem, tagAddr])
      (by rwa [tagMem, tagAddr]) (by rwa [tagAddr])
  have wroteImage : HasImage base wrote.mem := by
    have writes : wrote.mem = fixedCopyMemory s.mem (s.readReg64 .x5) (s.readReg64 .x16) 254 := by
      rw [memW]
      unfold copyTwoMemory copyTagMemory fixedCopyMemory
      rw [tagMem, tagAddr, tagOffset]
      rfl
    rw [writes]
    exact fixedCopyImage loaded outsideTag outsideLow outsideHigh
  have advancePC : wrote.pc = base + 364#64 := by
    rw [wrotePC, atStore, BitVec.add_assoc]
    rfl
  let shrunk := (wrote.writeReg64 .x17 (wrote.readReg64 .x17 - 64)).advancePC
  have sub := emitAt (s := wrote) (index := ⟨91, by rw [Image.arm64_size]; decide⟩)
    (inst := remove64) wroteImage liveW advancePC (by decide +kernel)
  have subEval : (program base).evalInst remove64 wrote = shrunk := by
    have value (x : Addr) : (evalAddSub .W64 .SUB x 64 none).1 = x - 64 := by
      simp only [evalAddSub, AddWithCarry64]
      bv_normalize
    change (wrote.writeReg64 .x17 (evalAddSub .W64 .SUB (wrote.readReg64 .x17) 64 none).1).advancePC = _
    rw [value]
  rw [subEval] at sub
  have loopPC : shrunk.pc = base + 368#64 := by
    change wrote.pc + 4#64 = _
    rw [advancePC, BitVec.add_assoc]
    rfl
  let finish := shrunk.setPC s.pc
  have jump := emitAt (s := shrunk) (index := ⟨92, by rw [Image.arm64_size]; decide⟩)
    (inst := loop64) wroteImage liveW loopPC (by decide +kernel)
  have jumpEval : (program base).evalInst loop64 shrunk = finish := by
    change shrunk.setPC (shrunk.pc + (-24#64)) = shrunk.setPC s.pc
    rw [loopPC, pc, BitVec.add_assoc]
    rfl
  rw [jumpEval] at jump
  refine ⟨finish, CountedPath.append guard (.step make (CountedPath.append stores (.step sub (.step jump (.refl _))))),
    rfl, liveW, ?_, ?_, ?_, ?_⟩
  · change wrote.mem = _
    rw [memW]
    unfold copyTwoMemory copyTagMemory fixedCopyMemory
    rw [tagMem, tagAddr, tagOffset]
    rfl
  · change wrote.readReg64 .x5 = _
    rw [cursorW, tagAddr, BitVec.add_assoc]
    rfl
  · change wrote.readReg64 .x16 = _
    rw [offsetW, tagOffset]
  · change wrote.readReg64 .x17 - 64 = _
    rw [lenW, tagLen]

private def tag60 : Instr := .moveWide .W32 .MOVZ .x0 238 0
private def remove60 : Instr := .addSubImm .W64 .SUB .x17 .x17 60 false

/-- If 65 to 67 bytes remain after the full fragments, emit a 60-byte
copy-two so the final copy can still encode at least four bytes. -/
theorem copy_spare_fragment {base : Addr} {s : State} (loaded : HasImage base s.mem)
    (running : s.status = .Running) (pc : s.pc = base + 372#64)
    (large : 64 < (s.readReg64 .x17).toNat)
    (tagWrite : s.mem.canWrite (s.readReg64 .x5) 1 = true)
    (offsetWrite : s.mem.canWrite (s.readReg64 .x5 + 1) 2 = true)
    (outsideTag : OutsideCode base (s.readReg64 .x5))
    (outsideLow : OutsideCode base (s.readReg64 .x5 + 1#64))
    (outsideHigh : OutsideCode base (s.readReg64 .x5 + 2#64)) :
    ∃ st, CountedEmitSteps base s st 6 ∧ st.pc = base + 396#64 ∧ st.status = .Running ∧
      st.mem = fixedCopyMemory s.mem (s.readReg64 .x5) (s.readReg64 .x16) 238 ∧
      st.readReg64 .x5 = s.readReg64 .x5 + 3 ∧
      st.readReg64 .x16 = s.readReg64 .x16 ∧ st.readReg64 .x17 = s.readReg64 .x17 - 60 := by
  obtain ⟨guarded, guard, memA, liveA, regsA, guardPC⟩ :=
    copy_guard .finalFragment loaded running pc
  have afterTest : guarded.pc = base + 380#64 := by
    have take : ¬CopyCheck.finalFragment.taken (s.readReg64 CopyCheck.finalFragment.reg) := by
      change ¬(s.readReg64 .x17).toNat ≤ 64
      omega
    rw [guardPC, ite_eq_right take, pc, BitVec.add_assoc]
    rfl
  have imageA : HasImage base guarded.mem := by rwa [memA]
  let tagged := (guarded.writeReg .W32 .x0 238).advancePC
  have make : EmitStep base guarded tagged :=
    emitAt (s := guarded) (index := ⟨95, by rw [Image.arm64_size]; decide⟩)
      (inst := tag60) imageA liveA afterTest (by decide +kernel)
  have atStore : tagged.pc = base + 384#64 := by
    change guarded.pc + 4#64 = _
    rw [afterTest, BitVec.add_assoc]
    rfl
  have imageTag : HasImage base tagged.mem := imageA
  have tagAddr : tagged.readReg64 .x5 = s.readReg64 .x5 := regSame regsA _
  have tagOffset : tagged.readReg64 .x16 = s.readReg64 .x16 := regSame regsA _
  have tagLen : tagged.readReg64 .x17 = s.readReg64 .x17 := regSame regsA _
  have tagMem : tagged.mem = s.mem := memA
  obtain ⟨wrote, stores, wrotePC, liveW, memW, cursorW, offsetW, lenW⟩ :=
    copy_two_stores imageTag liveA (.inr (.inl atStore)) (by rwa [tagMem, tagAddr])
      (by rwa [tagMem, tagAddr]) (by rwa [tagAddr])
  have wroteImage : HasImage base wrote.mem := by
    have writes : wrote.mem = fixedCopyMemory s.mem (s.readReg64 .x5) (s.readReg64 .x16) 238 := by
      rw [memW]
      unfold copyTwoMemory copyTagMemory fixedCopyMemory
      rw [tagMem, tagAddr, tagOffset]
      rfl
    rw [writes]
    exact fixedCopyImage loaded outsideTag outsideLow outsideHigh
  have advancePC : wrote.pc = base + 392#64 := by
    rw [wrotePC, atStore, BitVec.add_assoc]
    rfl
  let shrunk := (wrote.writeReg64 .x17 (wrote.readReg64 .x17 - 60)).advancePC
  have sub := emitAt (s := wrote) (index := ⟨98, by rw [Image.arm64_size]; decide⟩)
    (inst := remove60) wroteImage liveW advancePC (by decide +kernel)
  have subEval : (program base).evalInst remove60 wrote = shrunk := by
    have value (x : Addr) : (evalAddSub .W64 .SUB x 60 none).1 = x - 60 := by
      simp only [evalAddSub, AddWithCarry64]
      bv_normalize
    change (wrote.writeReg64 .x17 (evalAddSub .W64 .SUB (wrote.readReg64 .x17) 60 none).1).advancePC = _
    rw [value]
  rw [subEval] at sub
  have donePC : shrunk.pc = base + 396#64 := by
    change wrote.pc + 4#64 = _
    rw [advancePC, BitVec.add_assoc]
    rfl
  refine ⟨shrunk, CountedPath.append guard (.step make (CountedPath.append stores (.step sub (.refl _)))),
    donePC, liveW, ?_, ?_, ?_, ?_⟩
  · change wrote.mem = _
    rw [memW]
    unfold copyTwoMemory copyTagMemory fixedCopyMemory
    rw [tagMem, tagAddr, tagOffset]
    rfl
  · change wrote.readReg64 .x5 = _
    rw [cursorW, tagAddr, BitVec.add_assoc]
    rfl
  · change wrote.readReg64 .x16 = _
    rw [offsetW, tagOffset]
  · change wrote.readReg64 .x17 - 60 = _
    rw [lenW, tagLen]

end Snappy.CompressBlock.ARM64

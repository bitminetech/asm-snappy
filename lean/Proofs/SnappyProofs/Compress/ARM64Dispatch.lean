import SnappyProofs.Compress.ARM64Front
import SnappyProofs.Compress.ARM64BufferGates

namespace Snappy.Compress.ARM64

open Arm64

def dispatchPC (start : Invocation) : Addr :=
  match refusal start.place with
  | some .tooLarge => start.cpu.pc + 248#64
  | some _ => shortBuffer start.cpu.pc
  | none => start.cpu.pc + 112#64

def dispatchSchedule (start : Invocation) : List Access :=
  let base := start.cpu.pc
  let p := start.place
  stackPrelude base start.cpu.sp ++ inputSchedule base p.sourceHeader ++ fetches base [48, 52] ++
    if p.input.size < 2 ^ 32 then scratchSchedule base p.scratch.base ++
      (if p.scratchCapacity < 32776 then []
      else fetches base [72, 76, 80, 84, 88, 92, 96] ++ outputSchedule base p.target.base)
    else []

private theorem keptRegs {s t : State} (regs : t.regs = s.regs) (i : BitVec 5) :
    t.readReg64 (.gpr i) = s.readReg64 (.gpr i) := by simp [State.readReg64, regs]

private theorem scratch_header {start : Invocation} {s : State}
    (entry : Entry start) (live : FrontState start s) :
    s.mem.canRead (s.readReg64 .x21) 8 = true ∧
      (s.mem.read64 (s.readReg64 .x21)).toNat = start.place.scratchCapacity := by
  have cells := fun i hi => live.memory.cells (start.place.scratch.base + BitVec.ofNat 64 i)
    (entry.scratchHeader_immutable ⟨i, hi, rfl⟩)
  rw [live.scratch, read64_same_cells _ _ _ cells]
  exact ⟨readable_of_window live.memory.permissions cells entry.scratchHeader, entry.scratchCount⟩

private theorem target_header {start : Invocation} {s : State}
    (entry : Entry start) (live : FrontState start s) :
    s.mem.canRead (s.readReg64 .x22) 8 = true ∧
      (s.mem.read64 (s.readReg64 .x22)).toNat = start.place.outputCapacity := by
  have cells := fun i hi => live.memory.cells (start.place.target.base + BitVec.ofNat 64 i)
    (entry.targetHeader_immutable ⟨i, hi, rfl⟩)
  rw [live.target, read64_same_cells _ _ _ cells]
  exact ⟨readable_of_window live.memory.permissions cells entry.targetHeader, entry.targetCount⟩

theorem replay_dispatch {start : Invocation} (entry : Entry start) :
    ∃ next count trace, count ≤ 28 ∧ WrapperSteps start.cpu.pc count trace start.cpu next ∧
      next.pc = dispatchPC start ∧ FrontState start next ∧ trace = dispatchSchedule start := by
  obtain ⟨s, _, front, atSize, ready, prefixTrace⟩ := replay_front entry
  obtain ⟨a, _, mask, afterMask, mem, regs, sp, status, maskTrace⟩ :=
    replay_size_mask (ready.memory.wrapper_image entry) ready.running atSize
  have aLive := ready.transport mem status sp (keptRegs regs 19) (keptRegs regs 20) (keptRegs regs 21) (keptRegs regs 22)
  rw [ready.size] at afterMask
  by_cases countFits : start.place.input.size < 2 ^ 32
  · have notLarge : ¬ EthLib.Networking.Snappy.maxUncompressedLength < start.place.input.size := by
      change ¬ 4294967295 < start.place.input.size
      omega
    simp only [countFits, ite_true] at afterMask
    have hdr := scratch_header entry aLive
    obtain ⟨b, _, scratch, atScratch, bMem, bSP, bStatus, bRegs, scratchTrace⟩ :=
      replay_scratch_gate (aLive.memory.wrapper_image entry) aLive.running afterMask hdr.1
    have bLive := aLive.transport bMem bStatus bSP (bRegs 19 (by decide) (by decide))
      (bRegs 20 (by decide) (by decide)) (bRegs 21 (by decide) (by decide)) (bRegs 22 (by decide) (by decide))
    rw [hdr.2] at atScratch
    by_cases insufficientScratch : start.place.scratchCapacity < 32776
    · rw [ite_eq_left insufficientScratch] at atScratch
      refine ⟨b, _, _, by decide, (front.append mask).append scratch,
        by simpa [dispatchPC, refusal, notLarge, insufficientScratch] using atScratch, bLive, ?_⟩
      simp [dispatchSchedule, prefixTrace, maskTrace, scratchTrace, aLive.scratch, countFits, insufficientScratch, List.append_assoc]
    · rw [ite_eq_right insufficientScratch] at atScratch
      obtain ⟨c, _, cap, atCap, capValue, cMem, cSp, cStatus, cRegs, valueTrace⟩ :=
        replay_capacity_value (bLive.memory.wrapper_image entry) bLive.running atScratch
      have cLive := bLive.transport cMem cStatus cSp (cRegs 19 (by decide)) (cRegs 20 (by decide))
        (cRegs 21 (by decide)) (cRegs 22 (by decide))
      have room := target_header entry cLive
      obtain ⟨d, _, output, dPC, dMem, dSp, dStatus, dRegs, outputTrace⟩ :=
        replay_output_gate (cLive.memory.wrapper_image entry) cLive.running atCap room.1
      have dLive := cLive.transport dMem dStatus dSp (dRegs 19 (by decide)) (dRegs 20 (by decide))
        (dRegs 21 (by decide)) (dRegs 22 (by decide))
      rw [room.2, capValue, maxBytes_nat _ (by rwa [bLive.size]), bLive.size] at dPC
      by_cases capacity : start.place.outputCapacity <
          SnappyReference.byteListHeaderSize + SnappyReference.blockBound start.place.input.size <;>
        refine ⟨d, _, _, by decide, ((((front.append mask).append scratch).append cap).append output),
          by simpa [dispatchPC, refusal, notLarge, insufficientScratch, capacity] using dPC, dLive, ?_⟩
      all_goals simp [dispatchSchedule, prefixTrace, maskTrace, scratchTrace, aLive.scratch, valueTrace, outputTrace,
        cLive.target, countFits, insufficientScratch, List.append_assoc]
  · have large : EthLib.Networking.Snappy.maxUncompressedLength < start.place.input.size := by
      change 4294967295 < start.place.input.size
      omega
    refine ⟨a, _, _, by decide, front.append mask,
      by simpa [dispatchPC, refusal, large, countFits] using afterMask, aLive, ?_⟩
    simp [dispatchSchedule, prefixTrace, maskTrace, countFits]

end Snappy.Compress.ARM64

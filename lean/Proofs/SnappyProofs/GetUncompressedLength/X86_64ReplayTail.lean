import SnappyProofs.GetUncompressedLength.X86_64Return

namespace Snappy.GetUncompressedLength.X86_64

open X86
open Snappy.ReadLength.X86_64 (Access Site Region CallState callReference callABI containsOffset distinctAddresses
  fetchEvent readAfterStore)

private theorem imageAfterPublish {start : Invocation} (entry : Entry start) (memory : Mem) (value : Val)
    (image : WrapperImage start.place.code memory) :
    WrapperImage start.place.code (memory.writeSize .q start.place.output.base value) := by
  intro site member
  rw [← image site member]
  simp only [Site.bytesAt, List.length_map, List.length_range]
  apply List.map_congr_left
  intro byte memberByte
  have within := List.mem_range.mp memberByte
  have siteSize := (siteFits site member).1
  congr 1
  apply readAfterStore
  intro outByte outWithin overlap
  change outByte < 8 at outWithin
  have codeByte := containsOffset (entry.valid start.place.wrapperCode (by simp))
    (offset := site.offset + byte) (width := 1) (by change site.offset + byte + 1 ≤ 60; omega) (by decide)
  have outputByte := containsOffset (entry.valid start.place.output (by simp))
    (offset := outByte) (width := 1) (by have extent := entry.outputSize; omega) (by decide)
  change start.place.wrapperCode.contains
    (start.place.code + BitVec.ofNat 64 (site.offset + byte)) 1 at codeByte
  rw [BitVec.ofNat_add, ← BitVec.add_assoc, overlap] at codeByte
  exact distinctAddresses (entry.outputSeparate start.place.wrapperCode (by simp)) outputByte codeByte

def exitEvents (p : Placement) (succeeded : Bool) : List (List Access) :=
  [fetchEvent p.code 41 3, fetchEvent p.code 44 2] ++
  (if succeeded then
    [fetchEvent p.code 46 5 ++ [⟨.read, p.stackAt 24, 8⟩],
     fetchEvent p.code 51 3 ++ [⟨.write, p.output.base, 8⟩]] else []) ++
  [fetchEvent p.code 54 4, fetchEvent p.code 58 1 ++ [⟨.read, p.stackAt 40, 8⟩],
   fetchEvent p.code 59 1 ++ [⟨.read, p.stackAt 48, 8⟩]]

private theorem replayEpilogue (p : Placement) {s : Cpu}
    (image : WrapperImage p.code s.mem) (pc : s.rip = p.code + 54#64)
    (sp : s.regs.rsp = p.stackAt 8) (running : s.ms = none)
    (target : canonical (s.mem.readSize .q (p.stackAt 48)) = true) :
    Path p.code p.readerCode.base
      [fetchEvent p.code 54 4, fetchEvent p.code 58 1 ++ [⟨.read, p.stackAt 40, 8⟩],
       fetchEvent p.code 59 1 ++ [⟨.read, p.stackAt 48, 8⟩]]
      s (step returnCaller (step restoreRBX (step freeFrame s))) ∧
      sameMachineFrame s (step returnCaller (step restoreRBX (step freeFrame s))) := by
  let freed := step freeFrame s
  let restored := step restoreRBX freed
  have free := freeFrame_effect s running
  have freedLive : freed.ms = none := by rw [show freed = step freeFrame s from rfl, free]; exact running
  have freedPc : freed.rip = p.code + 58#64 := by
    rw [show freed = step freeFrame s from rfl, free]
    simp [Cpu.setRip, pc, BitVec.add_assoc]
  have freedSp : freed.regs.rsp = p.stackAt 40 := by
    rw [show freed = step freeFrame s from rfl, free]
    simp [Cpu.setReg, Value.writeView, Regs.set, sp, stackAt_add p 8 32]
  have freedMem : freed.mem = s.mem := by rw [show freed = step freeFrame s from rfl, free]; rfl
  have restore := restoreRBX_effect freed freedLive
  have restoredLive : restored.ms = none := by rw [show restored = step restoreRBX freed from rfl, restore]; exact freedLive
  have restoredPc : restored.rip = p.code + 59#64 := by
    rw [show restored = step restoreRBX freed from rfl, restore]
    simp [Cpu.setRip, freedPc, BitVec.add_assoc]
  have restoredSp : restored.regs.rsp = p.stackAt 48 := by
    rw [show restored = step restoreRBX freed from rfl, restore]
    simp [Cpu.setReg, Value.writeView, Regs.set, freedSp, stackAt_add p 40 8]
  have restoredMem : restored.mem = s.mem := by
    rw [show restored = step restoreRBX freed from rfl, restore]
    exact freedMem
  have canon : canonical (restored.mem.readSize .q restored.regs.rsp) = true := by
    rwa [restoredMem, restoredSp]
  have stepReturn := returnCaller_effect restored restoredLive canon
  have returnedLive : (step returnCaller restored).ms = none := by rw [stepReturn]; exact restoredLive
  have freeFrameView : sameMachineFrame s freed := by
    rw [show freed = step freeFrame s from rfl, free]
    simp [sameMachineFrame, Cpu.setRip, Cpu.setReg, Cpu.setFlags, Value.writeView, Regs.set, Flags.add, Flags.fromResult]
  have restoreFrameView : sameMachineFrame freed restored := by
    rw [show restored = step restoreRBX freed from rfl, restore]
    simp [sameMachineFrame, Cpu.setRip, Cpu.setReg, Value.writeView, Regs.set]
  have returnFrameView : sameMachineFrame restored (step returnCaller restored) := by
    rw [stepReturn]
    simp [sameMachineFrame, Cpu.setRip, Cpu.setReg, Value.writeView, Regs.set]
  have freeFetch := retireAt (reader := p.readerCode.base) (offset := 54) (instruction := freeFrame)
    (by decide +kernel) image pc running freedLive (rfl : step freeFrame s = freed)
  have restoreFetch := retireAt (reader := p.readerCode.base) (offset := 58) (instruction := restoreRBX)
    (by decide +kernel) (freedMem.symm ▸ image) freedPc freedLive restoredLive (rfl : step restoreRBX freed = restored)
  have returnFetch := retireAt (reader := p.readerCode.base) (offset := 59) (instruction := returnCaller)
    (by decide +kernel) (restoredMem.symm ▸ image) restoredPc restoredLive returnedLive rfl
  have path := Path.step freeFetch (Path.step restoreFetch (Path.step returnFetch (Path.done _)))
  refine ⟨?_, (freeFrameView.trans restoreFrameView).trans returnFrameView⟩
  change Path p.code p.readerCode.base _ s (step returnCaller restored)
  simpa [observes, Snappy.ReadLength.X86_64.instrAccesses, fetchEvent, freeFrame, restoreRBX, returnCaller,
    pc, freedPc, restoredPc, freedSp, restoredSp] using path

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem tailReplay {start : Invocation} {mid : CallState} (entry : Entry start) (running : mid.cpu.ms = none)
    (result : callReference (readerStart start) mid) (abi : callABI (readerStart start) mid) :
    Path start.place.code start.place.readerCode.base (exitEvents start.place (mid.cpu.regs.rax == 0#64))
      mid.cpu (finishInvocation start mid).cpu ∧ sameMachineFrame mid.cpu (finishInvocation start mid).cpu := by
  let p := start.place
  let s := mid.cpu
  obtain ⟨stack, output, pc⟩ := readerKeepsAddresses entry abi
  obtain ⟨branchTarget, _, _, _⟩ := resultArguments entry result abi
  have image := readerKeepsImage entry result
  let tested := s.undefBit.2.setFlags (Flags.logic .q s.regs.rax s.undefBit.1 s.flags)
  let checked := tested.setRip (s.rip + 3#64)
  let chosen := tested.setRip (if s.regs.rax = 0#64 then s.rip + 5#64 else s.rip + 13#64)
  have testEq : step testStatus s = checked := testStatus_effect s running
  have selectEq : step skipStore checked = chosen := by
    rw [← testEq]
    exact branch_effect s running branchTarget
  have checkedLive : checked.ms = none := running
  have checkedPc : checked.rip = p.code + 44#64 := by simp [checked, Cpu.setRip, pc, BitVec.add_assoc, p, s]
  have checkedImage : WrapperImage p.code checked.mem := image
  have chosenLive : chosen.ms = none := running
  have chosenSp : chosen.regs.rsp = p.stackAt 8 := stack
  have chosenOutput : chosen.regs.rbx = p.output.base := output
  have chosenImage : WrapperImage p.code chosen.mem := image
  have chooseFrame : sameMachineFrame s chosen := by
    simp [sameMachineFrame, chosen, tested, Cpu.setRip, Cpu.setFlags, Cpu.undefBit, Flags.logic, Flags.fromResult]
  have statusTest := retireAt (reader := p.readerCode.base) (offset := 41) (instruction := testStatus)
    (by decide +kernel) image pc running checkedLive testEq
  have statusBranch := retireAt (reader := p.readerCode.base) (offset := 44) (instruction := skipStore)
    (s := checked) (t := chosen) (by decide +kernel) checkedImage checkedPc checkedLive chosenLive selectEq
  have before : Path p.code p.readerCode.base [fetchEvent p.code 41 3, fetchEvent p.code 44 2] s chosen := by
    simpa [observes, Snappy.ReadLength.X86_64.instrAccesses, fetchEvent, testStatus, skipStore, pc, checkedPc, p, s]
      using Path.step statusTest (Path.step statusBranch (Path.done _))
  by_cases success : s.regs.rax = 0#64
  · have chosenPc : chosen.rip = p.code + 46#64 := by simp [chosen, success, Cpu.setRip, pc, BitVec.add_assoc, p, s]
    let copied := step loadLength chosen
    let published := step storeLength copied
    have copyEq := loadLength_effect chosen chosenLive
    have copiedLive : copied.ms = none := by rw [show copied = step loadLength chosen from rfl, copyEq]; exact chosenLive
    have copiedPc : copied.rip = p.code + 51#64 := by
      rw [show copied = step loadLength chosen from rfl, copyEq]
      simp [Cpu.setRip, chosenPc, BitVec.add_assoc]
    have copiedSp : copied.regs.rsp = p.stackAt 8 := by
      rw [show copied = step loadLength chosen from rfl, copyEq]
      simp [Cpu.setReg, Value.writeView, Regs.set, chosenSp]
    have copiedOutput : copied.regs.rbx = p.output.base := by
      rw [show copied = step loadLength chosen from rfl, copyEq]
      simp [Cpu.setReg, Value.writeView, Regs.set, chosenOutput]
    have copiedMemory : copied.mem = s.mem := by rw [show copied = step loadLength chosen from rfl, copyEq]; rfl
    have copyFrame : sameMachineFrame chosen copied := by
      rw [show copied = step loadLength chosen from rfl, copyEq]
      simp [sameMachineFrame, Cpu.setRip, Cpu.setReg, Value.writeView, Regs.set]
    have storeEq := storeLength_effect copied copiedLive
    have publishedLive : published.ms = none := by rw [show published = step storeLength copied from rfl, storeEq]; exact copiedLive
    have publishedPc : published.rip = p.code + 54#64 := by
      rw [show published = step storeLength copied from rfl, storeEq]
      simp [Cpu.setRip, copiedPc, BitVec.add_assoc]
    have publishedSp : published.regs.rsp = p.stackAt 8 := by
      rw [show published = step storeLength copied from rfl, storeEq]
      exact copiedSp
    have publishedMemory : published.mem = s.mem.writeSize .q p.output.base copied.regs.rcx := by
      rw [show published = step storeLength copied from rfl, storeEq, Cpu.setRip, Cpu.writeMem, copiedOutput, copiedMemory]
    have publishFrame : sameMachineFrame copied published := by
      rw [show published = step storeLength copied from rfl, storeEq]
      simp [sameMachineFrame, Cpu.setRip, Cpu.writeMem]
    have publishedImage := imageAfterPublish entry s.mem copied.regs.rcx image
    have preservedReturn : published.mem.readSize .q (p.stackAt 48) = returnAddress start := by
      rw [publishedMemory, readOtherWord s.mem (outputWordDisjoint entry (offset := 48) (by decide))]
      exact returnWord entry result
    have copiedFetch := retireAt (reader := p.readerCode.base) (offset := 46) (instruction := loadLength)
      (by decide +kernel) chosenImage chosenPc chosenLive copiedLive (rfl : step loadLength chosen = copied)
    have publishedFetch := retireAt (reader := p.readerCode.base) (offset := 51) (instruction := storeLength)
      (by decide +kernel) (copiedMemory.symm ▸ image) copiedPc copiedLive publishedLive
      (rfl : step storeLength copied = published)
    have publishPath : Path p.code p.readerCode.base
        [fetchEvent p.code 46 5 ++ [⟨.read, p.stackAt 24, 8⟩],
         fetchEvent p.code 51 3 ++ [⟨.write, p.output.base, 8⟩]] chosen published := by
      simpa [observes, Snappy.ReadLength.X86_64.instrAccesses, fetchEvent, loadLength, storeLength,
        tailOperand, chosenPc, chosenSp, copiedPc, copiedOutput, Ea.addr, Ea.offset, Regs.get, Size.bytes, stackAt_add p 8 16]
        using Path.step copiedFetch (Path.step publishedFetch (Path.done _))
    have tail := replayEpilogue p (publishedMemory.symm ▸ publishedImage) publishedPc publishedSp publishedLive
      (preservedReturn.symm ▸ entry.returnCanonical)
    have selected : chosen.rip = s.rip + 5#64 := by simp [chosen, success, Cpu.setRip]
    have finish : (finishInvocation start mid).cpu = step returnCaller (step restoreRBX (step freeFrame published)) := by
      change afterReadLength s = _
      unfold afterReadLength
      rw [testEq, selectEq]
      dsimp only
      rw [ite_eq_left selected]
    rw [finish]
    refine ⟨?_, ((chooseFrame.trans copyFrame).trans publishFrame).trans tail.2⟩
    simpa only [exitEvents, show (mid.cpu.regs.rax == 0#64) = true from beq_iff_eq.mpr success,
      ite_true, List.append_assoc] using before.append (publishPath.append tail.1)
  · have chosenPc : chosen.rip = p.code + 54#64 := by simp [chosen, success, Cpu.setRip, pc, BitVec.add_assoc, p, s]
    have savedReturn : chosen.mem.readSize .q (p.stackAt 48) = returnAddress start := returnWord entry result
    have tail := replayEpilogue p chosenImage chosenPc chosenSp chosenLive (savedReturn.symm ▸ entry.returnCanonical)
    have skipped : chosen.rip ≠ s.rip + 5#64 := by
      intro hit
      have address : chosen.rip = s.rip + 13#64 := by simp [chosen, success, Cpu.setRip]
      rw [address] at hit
      bv_omega
    have finish : (finishInvocation start mid).cpu = step returnCaller (step restoreRBX (step freeFrame chosen)) := by
      change afterReadLength s = _
      unfold afterReadLength
      rw [testEq, selectEq]
      dsimp only
      rw [ite_eq_right skipped]
    rw [finish]
    refine ⟨?_, chooseFrame.trans tail.2⟩
    simpa only [exitEvents, show (mid.cpu.regs.rax == 0#64) = false from beq_eq_false_iff_ne.mpr success,
      Bool.false_eq_true, ite_false, List.append_nil] using before.append tail.1

end Snappy.GetUncompressedLength.X86_64

import SnappyProofs.Uncompress.X86_64Publish

namespace Snappy.Uncompress.X86_64

open X86
open Snappy.ReadLength.X86_64 (Access)
open Snappy.GetUncompressedLength.X86_64 (sameMachineFrame)

private theorem read_result (cpu : Cpu) (live : cpu.ms = none) :
    step loadResult cpu = (cpu.setReg .q .rax (cpu.mem.readSize .q (cpu.regs.rsp + 24#64))).setRip (cpu.rip + 5#64) := by
  simp [loadResult, step, Cpu.stopped, live, wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.writeOperand, Cpu.readMem,
    Ea.addr, Ea.offset, Regs.get]

private theorem write_offset (cpu : Cpu) (live : cpu.ms = none) :
    step publishOffset cpu = (cpu.writeMem .q (cpu.regs.rbx + 8#64) 24#64).setRip (cpu.rip + 8#64) := by
  simp [publishOffset, step, Cpu.stopped, live, wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.writeOperand,
    Ea.addr, Ea.offset, Regs.get]

private theorem write_size (cpu : Cpu) (live : cpu.ms = none) :
    step publishSize cpu = (cpu.writeMem .q (cpu.regs.rbx + 16#64) cpu.regs.rax).setRip (cpu.rip + 4#64) := by
  simp [publishSize, step, Cpu.stopped, live, wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.writeOperand,
    Cpu.getReg, Ea.addr, Ea.offset, Regs.get]

private theorem zero_status (cpu : Cpu) (live : cpu.ms = none) :
    step clearStatus cpu = (((cpu.undefBit.2).setFlags
      (Flags.logic .d 0#64 cpu.undefBit.1 cpu.flags)).setReg .d .rax 0#64).setRip (cpu.rip + 2#64) := by
  simp [clearStatus, step, Cpu.stopped, live, wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.writeOperand,
    Cpu.getReg, Regs.get, Value.trunc]

def publishTrace (base stack output : Val) : List (List Access) :=
  [[⟨.fetch, base + 111#64, 5⟩, ⟨.read, stack + 24#64, 8⟩],
   [⟨.fetch, base + 116#64, 8⟩, ⟨.write, output + 8#64, 8⟩],
   [⟨.fetch, base + 124#64, 4⟩, ⟨.write, output + 16#64, 8⟩],
   [⟨.fetch, base + 128#64, 2⟩],
   [⟨.fetch, base + 130#64, 2⟩]]

set_option maxHeartbeats 2600000 in
theorem replay_publication {s : Invocation} {cpu : Cpu} (entry : Entry s)
    (live : cpu.ms = none) (pc : cpu.rip = s.place.code + 111#64)
    (destination : cpu.regs.rbx = s.place.output) (capacity : 24 ≤ s.place.capacity)
    (image : ImageLoaded s.place.code cpu.mem) :
    Path s.place.code (publishTrace s.place.code cpu.regs.rsp s.place.output) cpu (published cpu) ∧
      ImageLoaded s.place.code (published cpu).mem ∧ sameMachineFrame cpu (published cpu) := by
  let count := step loadResult cpu
  let offset := step publishOffset count
  let size := step publishSize offset
  let status := step clearStatus size
  have countEffect := read_result cpu live
  have countLive : count.ms = none := by unfold count; rw [countEffect]; exact live
  have countPC : count.rip = s.place.code + 116#64 := by
    unfold count
    simp [countEffect, Cpu.setRip, pc, BitVec.add_assoc]
  have countMem : count.mem = cpu.mem := by unfold count; rw [countEffect]; rfl
  have countDest : count.regs.rbx = s.place.output := by
    unfold count
    simp [countEffect, Cpu.setRip, Cpu.setReg, Regs.set, destination]
  have offsetEffect := write_offset count countLive
  have offsetLive : offset.ms = none := by unfold offset; rw [offsetEffect]; exact countLive
  have offsetPC : offset.rip = s.place.code + 124#64 := by
    unfold offset
    simp [offsetEffect, Cpu.setRip, Cpu.writeMem, countPC, BitVec.add_assoc]
  have offsetMem : offset.mem =
      cpu.mem.writeSize .q (s.place.output + 8#64) 24#64 := by
    unfold offset
    simp [offsetEffect, Cpu.setRip, Cpu.writeMem, countMem, countDest]
  have offsetDest : offset.regs.rbx = s.place.output := by unfold offset; rw [offsetEffect]; exact countDest
  have offsetImage : ImageLoaded s.place.code offset.mem := by
    rw [offsetMem]
    exact header_store_keeps_image entry image 8 (by decide) capacity 24#64
  have sizeEffect := write_size offset offsetLive
  have sizeLive : size.ms = none := by unfold size; rw [sizeEffect]; exact offsetLive
  have sizePC : size.rip = s.place.code + 128#64 := by
    unfold size
    simp [sizeEffect, Cpu.setRip, Cpu.writeMem, offsetPC, BitVec.add_assoc]
  have sizeMem : size.mem = offset.mem.writeSize .q (s.place.output + 16#64) offset.regs.rax := by
    unfold size
    simp [sizeEffect, Cpu.setRip, Cpu.writeMem, offsetDest]
  have sizeImage : ImageLoaded s.place.code size.mem := by
    rw [sizeMem]
    exact header_store_keeps_image entry offsetImage 16 (by decide) capacity offset.regs.rax
  have statusEffect := zero_status size sizeLive
  have statusLive : status.ms = none := by unfold status; rw [statusEffect]; exact sizeLive
  have statusPC : status.rip = s.place.code + 130#64 := by
    unfold status
    simp [statusEffect, Cpu.setRip, Cpu.undefBit, Cpu.setFlags, Cpu.setReg, sizePC, BitVec.add_assoc]
  have statusMem : status.mem = size.mem := by unfold status; rw [statusEffect]; rfl
  have target : canonical (cpu.rip + 26#64) = true := by
    rw [pc]
    simpa [BitVec.add_assoc] using entry.layout.wrapperValid.2 137 (by change 137 < 143; decide)
  have final := publication_effect cpu live target
  have first : observes loadResult loadResult.len cpu =
      [⟨.fetch, s.place.code + 111#64, 5⟩, ⟨.read, cpu.regs.rsp + 24#64, 8⟩] := by
    simp [observes, Snappy.GetUncompressedLength.X86_64.observes, Snappy.ReadLength.X86_64.instrAccesses,
      loadResult, Ea.addr, Ea.offset, Regs.get, Size.bytes, pc]
  have second : observes publishOffset publishOffset.len count =
      [⟨.fetch, s.place.code + 116#64, 8⟩, ⟨.write, s.place.output + 8#64, 8⟩] := by
    simp [observes, Snappy.GetUncompressedLength.X86_64.observes, Snappy.ReadLength.X86_64.instrAccesses,
      publishOffset, Ea.addr, Ea.offset, Regs.get, Size.bytes, countPC, countDest]
  have third : observes publishSize publishSize.len offset =
      [⟨.fetch, s.place.code + 124#64, 4⟩, ⟨.write, s.place.output + 16#64, 8⟩] := by
    simp [observes, Snappy.GetUncompressedLength.X86_64.observes, Snappy.ReadLength.X86_64.instrAccesses,
      publishSize, Ea.addr, Ea.offset, Regs.get, Size.bytes, offsetPC, offsetDest]
  have fourth : observes clearStatus clearStatus.len size = [⟨.fetch, s.place.code + 128#64, 2⟩] := by
    simp [observes, Snappy.GetUncompressedLength.X86_64.observes, Snappy.ReadLength.X86_64.instrAccesses,
      clearStatus, sizePC]
  have fifth : observes jumpToRestore jumpToRestore.len status = [⟨.fetch, s.place.code + 130#64, 2⟩] := by
    simp [observes, Snappy.GetUncompressedLength.X86_64.observes, Snappy.ReadLength.X86_64.instrAccesses,
      jumpToRestore, statusPC]
  have w1 := retireAt checked_finish.1 image pc live countLive (rfl : step loadResult cpu = count)
  have w2 := retireAt checked_finish.2.1 (countMem.symm ▸ image) countPC countLive offsetLive
    (rfl : step publishOffset count = offset)
  have w3 := retireAt checked_finish.2.2.1 offsetImage offsetPC offsetLive sizeLive
    (rfl : step publishSize offset = size)
  have w4 := retireAt checked_finish.2.2.2.1 sizeImage sizePC sizeLive statusLive
    (rfl : step clearStatus size = status)
  have w5 := retireAt checked_finish.2.2.2.2.1 (statusMem.symm ▸ sizeImage) statusPC statusLive final.1
    (rfl : step jumpToRestore status = published cpu)
  rw [first] at w1
  rw [second] at w2
  rw [third] at w3
  rw [fourth] at w4
  rw [fifth] at w5
  have atRestore : canonical (status.rip + 2#64 + 5#64) = true := by
    rw [statusPC]
    simpa [BitVec.add_assoc] using entry.layout.wrapperValid.2 137 (by change 137 < 143; decide)
  have finish : published cpu = status.setRip (status.rip + 2#64 + 5#64) := by
    unfold published
    change step jumpToRestore status = _
    simp [jumpToRestore, step, Cpu.stopped, statusLive, Cpu.setRipChecked, Cpu.setRip, atRestore]
  refine ⟨.step w1 (.step w2 (.step w3 (.step w4 (.step w5 (.done _))))), ?_, ?_⟩
  · rw [finish]
    exact statusMem.symm ▸ sizeImage
  · rw [finish]
    unfold status
    rw [statusEffect]
    unfold size
    rw [sizeEffect]
    unfold offset
    rw [offsetEffect]
    unfold count
    rw [countEffect]
    simp [sameMachineFrame, Cpu.setRip, Cpu.setReg, Regs.set, Cpu.undefBit, Cpu.setFlags, Cpu.writeMem,
      Flags.logic, Flags.fromResult]

end Snappy.Uncompress.X86_64

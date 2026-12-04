import SnappyProofs.UncompressBlock.ARM64Transfer
import SnappyProofs.UncompressBlock.ARM64Arithmetic

namespace Snappy.UncompressBlock.ARM64

open Arm64

def Transfer.repeatIndex (transfer : Transfer) : Nat :=
  transfer.index - (if transfer.wide then 2 else 1)

def Transfer.decrement (transfer : Transfer) : Instr :=
  .addSubImm .W64 .SUB (.gpr 9) (.gpr 9) (BitVec.ofNat 12 transfer.size.bytes) false

def Transfer.repeat (transfer : Transfer) : Instr :=
  .b (if transfer.wide then -20 else -16)

def Transfer.afterDecrement (transfer : Transfer) (current : State) : State :=
  { current with
    regs := current.regs.write 9 (current.regs.regs 9#5 - BitVec.ofNat 64 transfer.size.bytes)
    pc := current.pc + 4 }

def Transfer.afterRepeat (transfer : Transfer) (base : Address) (current : State) : State :=
  { transfer.afterDecrement current with pc := base + BitVec.ofNat 64 (4 * transfer.repeatIndex) }

private theorem repeat_decode (transfer : Transfer) :
    transfer.index + 2 < Image.arm64Words.length ∧ transfer.index + 3 < Image.arm64Words.length ∧
    decoded (transfer.index + 2) = some transfer.decrement ∧
    decoded (transfer.index + 3) = some transfer.repeat := by
  rcases transfer with ⟨literal, wide⟩
  cases literal <;> cases wide <;> decide +kernel

private theorem decrement_effect (transfer : Transfer) (base : Address) (current : State) :
    (program base).evalInst transfer.decrement current = transfer.afterDecrement current := by
  rcases transfer with ⟨literal, wide⟩
  cases literal <;> cases wide <;>
    simp [Program.evalInst, execInstWithSvc, Transfer.decrement, Transfer.afterDecrement, Transfer.size,
      evalAddSub, State.readReg, State.writeReg, State.readReg64, State.writeReg64,
      State.advancePC, RegFile.read]
  all_goals first
    | exact congrArg (current.regs.write 9#5) (subtract_word (current.regs.regs 9#5) 1#64)
    | exact congrArg (current.regs.write 9#5) (subtract_word (current.regs.regs 9#5) 8#64)

private theorem decrement_pc (transfer : Transfer) (base : Address) :
    base + BitVec.ofNat 64 (4 * (transfer.index + 2)) + 4#64 =
      base + BitVec.ofNat 64 (4 * (transfer.index + 3)) := by
  rcases transfer with ⟨literal, wide⟩
  cases literal <;> cases wide <;> simp [Transfer.index, BitVec.add_assoc]

private theorem repeat_effect (transfer : Transfer) (base : Address) (current : State)
    (pc : current.pc = base + BitVec.ofNat 64 (4 * (transfer.index + 2))) :
    (program base).evalInst transfer.repeat (transfer.afterDecrement current) =
      transfer.afterRepeat base current := by
  rcases transfer with ⟨literal, wide⟩
  cases literal <;> cases wide <;>
    simp [Program.evalInst, execInstWithSvc, Transfer.repeat, Transfer.afterRepeat,
      Transfer.afterDecrement, Transfer.repeatIndex, Transfer.index, State.setPC, pc, BitVec.add_assoc]

/-- Both loop tails subtract the same width as the completed transfer and
direct execution back to the loop's next length guard. -/
theorem replay_decrement_and_repeat {base : Address} {current : State} (transfer : Transfer)
    (running : current.status = .Running) (loaded : ImageLoaded base current.mem)
    (pc : current.pc = base + BitVec.ofNat 64 (4 * (transfer.index + 2))) :
    ∃ trace, TracedSteps base 2 trace current (transfer.afterRepeat base current) := by
  obtain ⟨decrementInside, repeatInside, decrementDecoded, repeatDecoded⟩ := repeat_decode transfer
  let mid := transfer.afterDecrement current
  have decrementFetch : (program base).fetchMem current.mem current.pc = some transfer.decrement := by
    rw [pc, fetch_word loaded decrementInside, decrementDecoded]
  have midPC : mid.pc = base + BitVec.ofNat 64 (4 * (transfer.index + 3)) := by
    change current.pc + 4#64 = _
    rw [pc, decrement_pc]
  have repeatFetch : (program base).fetchMem mid.mem mid.pc = some transfer.repeat := by
    have midLoaded : ImageLoaded base mid.mem := loaded
    rw [midPC, fetch_word midLoaded repeatInside, repeatDecoded]
  have next : TracedSteps base 1 (instructionAccess mid transfer.repeat ++ []) mid
      (transfer.afterRepeat base current) := by
    rw [← repeat_effect transfer base current pc]
    exact .step ⟨transfer.index + 3, repeatInside, midPC, repeatDecoded⟩ running repeatFetch (.done _)
  refine ⟨instructionAccess current transfer.decrement ++ (instructionAccess mid transfer.repeat ++ []),
    .step ⟨transfer.index + 2, decrementInside, pc, decrementDecoded⟩ running decrementFetch ?_⟩
  rw [decrement_effect]
  exact next

private theorem transfer_pc (transfer : Transfer) (base : Address) :
    base + BitVec.ofNat 64 (4 * transfer.index) + 8#64 =
      base + BitVec.ofNat 64 (4 * (transfer.index + 2)) := by
  rcases transfer with ⟨literal, wide⟩
  cases literal <;> cases wide <;> simp [Transfer.index, BitVec.add_assoc]

/-- One complete data-transfer iteration, from the load through the back
edge. It requires the source and output memory ranges already validated by
the surrounding parser or copy loop. -/
theorem replay_transfer_iteration {call current : State} (entry : CallEntry call) (transfer : Transfer)
    (running : current.status = .Running)
    (pc : current.pc = call.pc + BitVec.ofNat 64 (4 * transfer.index))
    (readable : current.mem.canRead (transfer.sourceAddress current) transfer.size.bytes = true)
    (writable : current.mem.canWrite (outputCursor current) transfer.size.bytes = true)
    (outside : CellsUnchangedOutsideOutput call current)
    (granted : ∀ lane < transfer.size.bytes,
      OutputByte call (outputCursor current + BitVec.ofNat 64 lane)) :
    ∃ trace, TracedSteps call.pc 4 trace current (transfer.afterRepeat call.pc (transfer.after current)) ∧
      CellsUnchangedOutsideOutput call (transfer.afterRepeat call.pc (transfer.after current)) := by
  have oldImage := loaded_outside_output entry outside
  obtain ⟨transfers, path⟩ := replay_transfer transfer running oldImage pc readable writable
  have newOutside := transfer.writes_only_output outside granted
  have newImage := loaded_outside_output entry newOutside
  have landed : (transfer.after current).pc =
      call.pc + BitVec.ofNat 64 (4 * (transfer.index + 2)) := by
    change current.pc + 8#64 = _
    rw [pc, transfer_pc]
  obtain ⟨tail, ending⟩ := replay_decrement_and_repeat (current := transfer.after current) transfer running newImage landed
  exact ⟨transfers ++ tail, path.append ending, newOutside⟩

end Snappy.UncompressBlock.ARM64

import SnappyProofs.UncompressBlock.ARM64Feed
import SnappyProofs.UncompressBlock.ARM64LiteralLength

namespace Snappy.UncompressBlock.ARM64

open Arm64

private def longLengthInstructions : List Instr :=
  [.ldr .W32 .B8 false (.gpr 11) (.PostIndex (.gpr 2) 1),
   .dataProc2 .W64 .LSLV (.gpr 11) (.gpr 11) (.gpr 12),
   .logicalShift .W64 .ORR (.gpr 9) (.gpr 9) (.gpr 11) .LSL 0,
   .addSubImm .W64 .ADD (.gpr 12) (.gpr 12) 8 false,
   .addSubImm .W64 .SUBS (.gpr 10) (.gpr 10) 1 false,
   .bCond .NE (-20)]

private theorem long_length_decode :
    ∀ index : Fin 6, decoded (21 + index.val) = some longLengthInstructions[index.val]! := by
  decide +kernel

private def lengthPrefix (base : Address) (state : State) (count : Nat) : State :=
  (longLengthInstructions.take count).foldl
    (fun current instruction => (program base).evalInst instruction current) state

def longLengthValue (state : State) : BitVec 64 :=
  let next := (state.mem.read8 (state.regs.regs 2#5)).zeroExtend 64
  state.regs.regs 9#5 ||| (next <<< ((state.regs.regs 12#5).toNat % 64))

private theorem normalized_sub_one (word : BitVec 64) :
    (AddWithCarry64 word 18446744073709551614#64 true).1 = word - 1#64 :=
  subtract_word word 1#64

private theorem normalized_sub_zero (word : BitVec 64) :
    (AddWithCarry64 word 18446744073709551614#64 true).2.z = (word == 1#64) :=
  subtract_zero word 1#64

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3000000 in
set_option linter.unusedSimpArgs false in
private theorem prefix_positions (base : Address) (state : State) (count : Nat)
    (inside : count ≤ 5) (readable : state.mem.canRead (state.regs.regs 2#5) 1 = true) :
    let current := lengthPrefix base state count
    current.pc = state.pc + BitVec.ofNat 64 (4 * count) ∧
      current.status = state.status ∧ current.mem = state.mem := by
  have positions : count = 0 ∨ count = 1 ∨ count = 2 ∨ count = 3 ∨ count = 4 ∨ count = 5 := by omega
  rcases positions with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [lengthPrefix, longLengthInstructions, Program.evalInst, execInstWithSvc, evalAddrMode,
      checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, State.readReg64, State.writeReg,
      State.writeReg64, State.advancePC, State.setStatus, State.setPState, evalAddSub,
      evalLogical, State.readReg, RegFile.read, RegFile.write, readable, BitVec.add_assoc]

private theorem length_prefix_next (base : Address) (state : State) (index : Nat)
    (inside : index < 6) :
    lengthPrefix base state (index + 1) =
      (program base).evalInst longLengthInstructions[index]! (lengthPrefix base state index) := by
  change index < longLengthInstructions.length at inside
  unfold lengthPrefix
  rw [List.take_succ_eq_append_getElem inside, List.foldl_append]
  simp only [List.foldl_cons, List.foldl_nil, getElem!_pos longLengthInstructions index inside]

private theorem replay_length_prefix {base : Address} {state : State} (count : Nat)
    (inside : count ≤ 6) (running : state.status = .Running)
    (pc : state.pc = base + 84#64) (loaded : ImageLoaded base state.mem)
    (readable : state.mem.canRead (state.regs.regs 2#5) 1 = true) :
    ∃ trace, MetadataRun base count trace (prefixWords base 21 longLengthInstructions state count) state (lengthPrefix base state count) := by
  induction count with
  | zero => exact ⟨[], .done state⟩
  | succ count ih =>
    obtain ⟨trace, executed⟩ := ih (by omega)
    obtain ⟨pos, live, bytes⟩ := prefix_positions base state count (by omega) readable
    have decodedAt := long_length_decode ⟨count, by omega⟩
    change decoded (21 + count) = some longLengthInstructions[count]! at decodedAt
    have currentPC : (lengthPrefix base state count).pc = base + BitVec.ofNat 64 (4 * (21 + count)) := by
      rw [pos, pc]
      simp [Nat.mul_add, BitVec.ofNat_add, BitVec.add_assoc]
    have currentLoaded : ImageLoaded base (lengthPrefix base state count).mem := bytes.symm ▸ loaded
    have next := MetadataRun.single (by omega : 21 + count < 95) decodedAt (live.trans running)
      currentLoaded currentPC
    rw [← length_prefix_next base state count (by omega)] at next
    exact ⟨trace ++ _, executed.append next⟩

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3000000 in
set_option linter.unusedSimpArgs false in
private theorem long_length_effect (base : Address) (state : State)
    (pc : state.pc = base + 84#64) (readable : state.mem.canRead (state.regs.regs 2#5) 1 = true) :
    let next := lengthPrefix base state 6
    next.pc = base + (if state.regs.regs 10#5 = 1#64 then 108#64 else 84#64) ∧
      next.regs.regs 2#5 = state.regs.regs 2#5 + 1#64 ∧
      next.regs.regs 9#5 = longLengthValue state ∧
      next.regs.regs 10#5 = state.regs.regs 10#5 - 1#64 ∧
      next.regs.regs 12#5 = state.regs.regs 12#5 + 8#64 ∧
      next.mem = state.mem ∧ next.status = state.status := by
  by_cases last : state.regs.regs 10#5 = 1#64 <;>
    simp [lengthPrefix, longLengthInstructions, Program.evalInst, execInstWithSvc, evalAddrMode,
      checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, State.readReg64, State.writeReg,
      State.writeReg64, State.advancePC, State.setPC, State.setStatus, State.setPState, evalAddSub,
      evalLogical, State.readReg, RegFile.read, RegFile.write, readable, Memory.readSized,
      ConditionHolds, add_word, normalized_sub_one, normalized_sub_zero,
      shiftVal, shift64, longLengthValue, pc, last, BitVec.add_assoc]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3000000 in
set_option linter.unusedSimpArgs false in
private theorem length_keeps_register (base : Address) (state : State) (index : BitVec 5)
    (pc : state.pc = base + 84#64) (readable : state.mem.canRead (state.regs.regs 2#5) 1 = true)
    (notSource : index ≠ 2#5) (notAccumulator : index ≠ 9#5) (notCount : index ≠ 10#5)
    (notByte : index ≠ 11#5) (notShift : index ≠ 12#5) :
    (lengthPrefix base state 6).regs.regs index = state.regs.regs index := by
  by_cases last : state.regs.regs 10#5 = 1#64 <;>
    simp [lengthPrefix, longLengthInstructions, Program.evalInst, execInstWithSvc, evalAddrMode,
      checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, State.readReg64, State.writeReg,
      State.writeReg64, State.advancePC, State.setPC, State.setStatus, State.setPState, evalAddSub,
      evalLogical, State.readReg, RegFile.read, RegFile.write, readable, ConditionHolds,
      normalized_sub_zero, pc, last, notSource, notAccumulator, notCount, notByte, notShift]

/-- A long literal's length loop consumes one little-endian length byte,
advances its shift, and leaves the count used by the next loop test. -/
theorem replay_long_length_step {base : Address} {state : State}
    (running : state.status = .Running) (loaded : ImageLoaded base state.mem)
    (pc : state.pc = base + 84#64) (readable : state.mem.canRead (state.regs.regs 2#5) 1 = true) :
    ∃ next trace, MetadataRun base 6 trace [(state.mem.read8 (state.regs.regs 2#5)).zeroExtend 64] state next ∧
      next.pc = base + (if state.regs.regs 10#5 = 1#64 then 108#64 else 84#64) ∧
      next.regs.regs 2#5 = state.regs.regs 2#5 + 1#64 ∧
      next.regs.regs 9#5 = longLengthValue state ∧
      next.regs.regs 10#5 = state.regs.regs 10#5 - 1#64 ∧
      next.regs.regs 12#5 = state.regs.regs 12#5 + 8#64 ∧
      next.mem = state.mem ∧ next.status = .Running ∧
      (∀ index : BitVec 5, index ≠ 2#5 → index ≠ 9#5 → index ≠ 10#5 →
        index ≠ 11#5 → index ≠ 12#5 → next.regs.regs index = state.regs.regs index) := by
  obtain ⟨trace, path⟩ := replay_length_prefix 6 (by decide) running pc loaded readable
  obtain ⟨target, source, accumulator, counter, shift, memory, live⟩ :=
    long_length_effect base state pc readable
  have words : prefixWords base 21 longLengthInstructions state 6 =
      [(state.mem.read8 (state.regs.regs 2#5)).zeroExtend 64] := rfl
  rw [words] at path
  exact ⟨_, trace, path, target, source, accumulator, counter, shift, memory, live.trans running, (fun index => length_keeps_register base state index pc readable)⟩

end Snappy.UncompressBlock.ARM64

import SnappyProofs.UncompressBlock.RISCV64Transfer

noncomputable section

namespace Snappy.UncompressBlock.RISCV64

open LeanRV64D LeanRV64D.Functions SnappyProofs.RISCV64Scalar
open Snappy.ReadLength.RISCV64 (Event afterBranch)

def transferMemory (memory : Memory) (source destination : Addr) : Nat → Memory
  | 0 => memory
  | count + 1 =>
    transferMemory (memory.write8 destination (memory.read8 source)) (source + 1) (destination + 1) count

def transferSchedule (base : Addr) (move : Transfer) (source destination : Addr) : Nat → List Event
  | 0 => [scheduled base move.offset]
  | count + 1 => transferStepSchedule base move source destination ++
    transferSchedule base move (source + 1) (destination + 1) count

private theorem Transfer.source_after (move : Transfer) (s : CPU) (byte : BitVec 8) :
    (move.nextRegisters s byte).reg move.source = s.reg move.source + 1 := by
  cases move <;> simp [Transfer.nextRegisters, Transfer.source, Transfer.scratch,
    remainingReg, destinationReg, reg_put]

private theorem Transfer.destination_after (move : Transfer) (s : CPU) (byte : BitVec 8) :
    (move.nextRegisters s byte).reg destinationReg = s.reg destinationReg + 1 := by
  cases move <;> simp [Transfer.nextRegisters, Transfer.source, Transfer.scratch,
    remainingReg, destinationReg, reg_put]

private theorem Transfer.remaining_after (move : Transfer) (s : CPU) (byte : BitVec 8) :
    (move.nextRegisters s byte).reg remainingReg = s.reg remainingReg - 1 := by
  cases move <;> simp [Transfer.nextRegisters, Transfer.source, Transfer.scratch,
    remainingReg, destinationReg, reg_put]

private theorem Transfer.other_after (move : Transfer) (s : CPU) (byte : BitVec 8) (register : Reg)
    (notSource : register ≠ move.source) (notDest : register ≠ destinationReg)
    (notCount : register ≠ remainingReg) (notScratch : register ≠ move.scratch) :
    (move.nextRegisters s byte).reg register = s.reg register := by
  by_cases isZero : register = 0#5
  · subst register
    rfl
  · simp [Transfer.nextRegisters, reg_put, isZero, notSource, notDest, notCount, notScratch]

private theorem add_one_nat (index : Nat) :
    (1 : Addr) + BitVec.ofNat 64 index = BitVec.ofNat 64 (1 + index) :=
  (BitVec.ofNat_add 1 index).symm

structure TransferResult (call : Invocation) (move : Transfer) (start final : View)
    (count : Nat) (trace : List Event) : Prop where
  bound : trace.length = 7 * count + 1
  schedule : trace = transferSchedule call.place.code move (start.registers.reg move.source)
    (start.registers.reg destinationReg) count
  replay : ScopedPath call.place trace start.machine final.machine
  live : Live call final
  exit : final.registers.pc = call.place.code + BitVec.ofNat 64 (move.offset + 20)
  source : final.registers.reg move.source = start.registers.reg move.source + BitVec.ofNat 64 count
  destination : final.registers.reg destinationReg = start.registers.reg destinationReg + BitVec.ofNat 64 count
  countZero : final.registers.reg remainingReg = 0
  memory : final.memory = transferMemory start.memory (start.registers.reg move.source)
    (start.registers.reg destinationReg) count
  other : ∀ register, register ≠ move.source → register ≠ destinationReg →
    register ≠ remainingReg → register ≠ move.scratch → final.registers.reg register = start.registers.reg register

/-- Retire the selected byte loop and its exit branch. For a match the
source and destination may overlap, and each load sees the earlier stores. -/
theorem replay_transfer_loop {call : Invocation} (move : Transfer) (entry : Entry call) (count : Nat)
    {current : View} (live : Live call current)
    (atGuard : current.registers.pc = call.place.code + BitVec.ofNat 64 move.offset)
    (size : current.registers.reg remainingReg = BitVec.ofNat 64 count) (wordCount : count < 2 ^ 64)
    (readable : ∀ index < count, PermittedRead call.place (current.registers.reg move.source + BitVec.ofNat 64 index) 1)
    (writable : ∀ index < count, PermittedWrite call.place
      (current.registers.reg destinationReg + BitVec.ofNat 64 index) 1) :
    ∃ final trace, TransferResult call move current final count trace := by
  induction count generalizing current with
  | zero =>
    have exit := replay_transfer_exit move entry live atGuard size
    let final : View := ⟨afterBranch current.machine current.registers true 20,
      { current.registers with pc := call.place.code + BitVec.ofNat 64 (move.offset + 20) }, current.memory⟩
    exact ⟨final, _, rfl, congrArg (· :: []) (transfer_guard_event move atGuard), exit.1, exit.2, rfl, by simp [final, CPU.reg], by simp [final, CPU.reg],
      size, rfl, fun _ _ _ _ _ => rfl⟩
  | succ count ih =>
    have happening : current.registers.reg remainingReg ≠ 0 := by
      intro zero
      have converted := congrArg BitVec.toNat (size.symm.trans zero)
      have zeroNat : (0 : Addr).toNat = 0 := rfl
      simp only [BitVec.toNat_ofNat, zeroNat, Nat.mod_eq_of_lt wordCount] at converted
      omega
    have readFirst : PermittedRead call.place (current.registers.reg move.source) 1 := by
      simpa using readable 0 (by omega)
    have writeFirst : PermittedWrite call.place (current.registers.reg destinationReg) 1 := by
      simpa using writable 0 (by omega)
    obtain ⟨machine, head, headSize, headSchedule, headPath, headLive⟩ :=
      replay_transfer_byte move entry live atGuard happening readFirst writeFirst
    let byte := current.memory.read8 (current.registers.reg move.source)
    let next : View := ⟨machine, move.nextRegisters current.registers byte,
      current.memory.write8 (current.registers.reg destinationReg) byte⟩
    have nextPC : next.registers.pc = call.place.code + BitVec.ofNat 64 move.offset := atGuard
    have nextCount : next.registers.reg remainingReg = BitVec.ofNat 64 count := by
      change (move.nextRegisters current.registers byte).reg remainingReg = _
      rw [move.remaining_after, size, BitVec.ofNat_add]
      change BitVec.ofNat 64 count + 1#64 - 1#64 = _
      rw [BitVec.add_sub_cancel]
    have source : next.registers.reg move.source = current.registers.reg move.source + 1 :=
      move.source_after current.registers byte
    have dest : next.registers.reg destinationReg = current.registers.reg destinationReg + 1 :=
      move.destination_after current.registers byte
    have nextRead : ∀ index < count, PermittedRead call.place
        (next.registers.reg move.source + BitVec.ofNat 64 index) 1 := by
      intro index inside
      rw [source, BitVec.add_assoc, add_one_nat]
      exact readable (1 + index) (by omega)
    have nextWrite : ∀ index < count, PermittedWrite call.place
        (next.registers.reg destinationReg + BitVec.ofNat 64 index) 1 := by
      intro index inside
      rw [dest, BitVec.add_assoc, add_one_nat]
      exact writable (1 + index) (by omega)
    obtain ⟨final, rest, result⟩ := ih (current := next) headLive nextPC nextCount (by omega) nextRead nextWrite
    refine ⟨final, head ++ rest, ?_, ?_, headPath.append result.replay, result.live, result.exit,
      ?_, ?_, result.countZero, ?_, ?_⟩
    · rw [List.length_append, headSize, result.bound]
      omega
    · rw [headSchedule, result.schedule, source, dest]
      rfl
    · rw [result.source, source, BitVec.add_assoc, add_one_nat, Nat.add_comm 1 count]
    · rw [result.destination, dest, BitVec.add_assoc, add_one_nat, Nat.add_comm 1 count]
    · rw [result.memory, source, dest]
      rfl
    · intro register a b c d
      exact (result.other register a b c d).trans (move.other_after current.registers byte register a b c d)

end Snappy.UncompressBlock.RISCV64

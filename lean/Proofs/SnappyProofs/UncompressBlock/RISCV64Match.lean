import SnappyProofs.UncompressBlock.RISCV64Literal

noncomputable section

namespace Snappy.UncompressBlock.RISCV64

open SnappyProofs.RISCV64Scalar
open Snappy.ReadLength.RISCV64 (Event containsOffset afterJump)
open EthLib.Networking.Snappy

theorem replay_match {call : Invocation} {current : View} {consumed length offset : Nat} {produced : ByteArray}
    (entry : Entry call) (p : Position call current consumed produced)
    (pc : current.registers.pc = addressAt call.place.code 268)
    (count : current.registers.reg 6 = BitVec.ofNat 64 length)
    (source : current.registers.reg 29 = addressAt call.place.output.base (produced.size - offset))
    (positive : 0 < offset) (offsetFits : offset ≤ produced.size)
    (outputFits : produced.size + length ≤ call.place.output.size) :
    ∃ result next trace, copyBytes produced offset length = .ok result ∧ trace.length = 7 * length + 2 ∧
      trace = transferSchedule call.place.code .copy (addressAt call.place.output.base (produced.size - offset))
        (addressAt call.place.output.base produced.size) length ++ [scheduled call.place.code 288] ∧
      ScopedPath call.place trace current.machine next.machine ∧ LoopEntry call next consumed result := by
  have bounded : length < 2 ^ 64 := by have := entry.outputEnd; omega
  have word : produced.size + length < 2 ^ 64 := by have := entry.outputEnd; omega
  have feed : ∀ i < length, PermittedRead call.place
      (current.registers.reg Transfer.copy.source + BitVec.ofNat 64 i) 1 := by
    intro i inside
    change PermittedRead call.place (current.registers.reg 29 + BitVec.ofNat 64 i) 1
    rw [source, address_add]
    exact .inr (.inr (.inr (containsOffset entry.outputValid (by omega) (by decide))))
  have store : ∀ i < length, PermittedWrite call.place
      (current.registers.reg destinationReg + BitVec.ofNat 64 i) 1 := by
    intro i inside
    change PermittedWrite call.place (current.registers.reg 16 + BitVec.ofNat 64 i) 1
    rw [p.output, address_add]
    exact containsOffset entry.outputValid (by omega) (by decide)
  obtain ⟨after, first, transfer⟩ := replay_transfer_loop .copy entry length p.machine pc count bounded feed store
  have next := replay_transfer_retry .copy entry transfer.live transfer.exit
  let final : View := ⟨afterJump after.machine after.registers (call.place.code + 14#64),
    { after.registers with pc := call.place.code + 14#64 }, after.memory⟩
  obtain ⟨result, ref, size, bytes⟩ := transfer_copy_reference p.initialized positive offsetFits length word
  have view : ByteView final.memory call.place.output.base result := by
    change ByteView after.memory _ _
    rw [transfer.memory]
    change ByteView (transferMemory current.memory (current.registers.reg 29)
      (current.registers.reg 16) length) _ _
    rw [source, p.output]
    exact bytes
  have unchanged (r : Reg) (a : r ≠ 29) (b : r ≠ 16) (c : r ≠ 6) (d : r ≠ 30) :
      final.registers.reg r = current.registers.reg r := transfer.other r a b c d
  refine ⟨result, final, _, ref, ?_, ?_, transfer.replay.append next.1,
    ⟨⟨next.2, p.inputBound, by rwa [size], ?_, ?_, ?_, ?_, ?_, view, ?_⟩, rfl⟩⟩
  · rw [List.length_append, transfer.bound]
    rfl
  · rw [transfer.schedule, transfer_retry_event .copy transfer.exit]
    have src : current.registers.reg Transfer.copy.source = _ := source
    have dest : current.registers.reg destinationReg = _ := p.output
    rw [src, dest]
    rfl
  · exact (unchanged 12 (by decide) (by decide) (by decide) (by decide)).trans p.source
  · exact (unchanged 13 (by decide) (by decide) (by decide) (by decide)).trans p.inputEnd
  · exact (unchanged 14 (by decide) (by decide) (by decide) (by decide)).trans p.outputBase
  · exact (unchanged 15 (by decide) (by decide) (by decide) (by decide)).trans p.outputEnd
  · change after.registers.reg 16 = _
    rw [size]
    have moved := transfer.destination
    change after.registers.reg 16 = current.registers.reg 16 + _ at moved
    rw [moved, p.output, address_add]
  · intro r saved
    have volatile (n : Reg) (scratch : ¬PreservedRegister n) : r ≠ n := fun same => scratch (same ▸ saved)
    exact (unchanged r (volatile 29 (by decide)) (volatile 16 (by decide))
      (volatile 6 (by decide)) (volatile 30 (by decide))).trans (p.abi r saved)

end Snappy.UncompressBlock.RISCV64

import SnappyProofs.FrameUncompress.RISCV64BlockSource
import SnappyProofs.FrameUncompress.RISCV64BlockDest
import SnappyProofs.FrameUncompress.RISCV64BlockLayout

noncomputable section

namespace Snappy.FrameUncompress.RISCV64

open SnappyProofs.RISCV64Scalar

theorem blockPacked {start : Invocation} {before source destination called : Cursor start}
    {payload extent consumed produced n : Nat}
    (first : BlockSource start before source)
    (second : BlockDest start source destination) (jumped : BlockSetup start destination called)
    (sp : before.cpu.reg 2 = start.place.stack)
    (sourceBase : before.memory.read64 (stackSlot start.place 10) = start.place.data + BitVec.ofNat 64 payload)
    (sourceCount : before.memory.read64 (stackSlot start.place 11) = BitVec.ofNat 64 extent)
    (used : before.cpu.reg 28 = BitVec.ofNat 64 consumed)
    (out : before.cpu.reg 23 = BitVec.ofNat 64 produced) (decoded : before.cpu.reg 7 = BitVec.ofNat 64 n)
    (small : consumed ≤ extent) (sourceRange : payload + extent ≤ start.place.bytes.size)
    (outputRange : 24 + produced + n ≤ start.place.outputBytes.size) :
    BlockReady start called (payload + consumed) (extent - consumed) (24 + produced) n := by
  have sourceSP := (first.registers 2 (by decide)).trans sp
  have destSP := (second.registers 2 (by decide)).trans sourceSP
  refine ⟨jumped.pc, jumped.ra, (jumped.registers 2 (by decide) (by decide) (by decide)).trans destSP,
    jumped.descriptor, jumped.output, ?_, ?_, ?_, ?_, by omega, outputRange⟩
  · rw [jumped.memory, second.memory, blockDestMemory, slotPairWord, ite_eq_right (by decide : (10 : Fin 16) ≠ 13),
      slotPairWord, ite_eq_right (by decide : (10 : Fin 16) ≠ 12), first.memory, blockSourceMemory,
      slotPairWord, ite_eq_right (by decide : (10 : Fin 16) ≠ 11), slotPairWord, ite_eq_left rfl, sourceBase, used,
      BitVec.add_assoc, BitVec.ofNat_add]
  · rw [jumped.memory, second.memory, blockDestMemory, slotPairWord, ite_eq_right (by decide : (11 : Fin 16) ≠ 13),
      slotPairWord, ite_eq_right (by decide : (11 : Fin 16) ≠ 12), first.memory, blockSourceMemory,
      slotPairWord, ite_eq_left rfl, sourceCount, used]
    have words : BitVec.ofNat 64 (extent - consumed) + BitVec.ofNat 64 consumed = BitVec.ofNat 64 extent := by
      rw [← BitVec.ofNat_add, Nat.sub_add_cancel small]
    bv_omega
  · rw [jumped.memory, second.memory, blockDestMemory, slotPairWord, ite_eq_right (by decide : (12 : Fin 16) ≠ 13),
      slotPairWord, ite_eq_left rfl, first.registers 23 (by decide), out, rawDestination,
      BitVec.add_assoc, BitVec.ofNat_add]
  · rw [jumped.memory, second.memory, blockDestMemory, slotPairWord, ite_eq_left rfl,
      first.registers 7 (by decide), decoded]

end Snappy.FrameUncompress.RISCV64

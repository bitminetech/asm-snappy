import SnappyProofs.FrameCompress.RISCV64FixedRegs
import SnappyProofs.FrameCompress.RISCV64StackRows
import SnappyProofs.FrameCompress.RISCV64ChunkGate
import SnappyProofs.FrameCompress.RISCV64CRCInput

noncomputable section

set_option maxRecDepth 20000
set_option maxHeartbeats 14000000
set_option linter.unusedSimpArgs false

namespace Snappy.FrameCompress.RISCV64
open LeanRV64D LeanRV64D.Functions SnappyProofs.RISCV64Scalar
open Snappy.Compress.RISCV64
open Snappy.ReadLength.RISCV64 (Event pcEven_offset)
open SnappyProofs.ARM64Memory

private def sourceOp : List Operation := [.add 5 9 21]

private theorem source_linked : Linear 144 sourceOp :=
  .step (reviewed 144) rfl rfl rfl rfl (.stop _)

private def crcArgs : List Operation := [.cStackAddress 2 20, .cStackAddress 3 24]

private theorem crc_args_linked : Linear 152 crcArgs :=
  .step (reviewed 152) rfl rfl rfl rfl (.step (reviewed 154) rfl rfl rfl rfl (.stop _))

def crcCallTrace (p : Placement) : List Event :=
  linearTrace p.code 144 sourceOp ++
  [Snappy.ReadLength.RISCV64.site p.code 148 2 [⟨.write,p.stackAt 80,8⟩],
    Snappy.ReadLength.RISCV64.site p.code 150 2 [⟨.write,p.stackAt 88,8⟩]] ++
  linearTrace p.code 152 crcArgs ++ [Snappy.ReadLength.RISCV64.site p.code 156 4]

theorem prepare_crc {start : Invocation} {raw : Encoder.Image} (entry : Entry raw start) (cur : Cursor start)
    {position cursor width : Nat} (pc : cur.cpu.pc = start.place.code + 144#64)
    (state : LoopRegisters start.place cur.cpu position cursor)
    (count : cur.cpu.reg 23 = BitVec.ofNat 64 width) (fits : position + width ≤ start.place.bytes.length) :
    ∃ after : Cursor start, Path start.place.code (crcCallTrace start.place) cur.machine after.machine ∧
      CRCReady start after position width ∧ LoopRegisters start.place after.cpu position cursor ∧
      after.cpu.reg 23 = cur.cpu.reg 23 ∧ FixedRegs cur.cpu after.cpu ∧
      after.memory = (cur.memory.write64 (start.place.stackAt 80) (chunkAddress start.place position)).write64
        (start.place.stackAt 88) (BitVec.ofNat 64 width) := by
  obtain ⟨source, calcSource, srcCPU, srcMem⟩ := source_linked.replay entry cur pc
  have pc148 : source.cpu.pc = start.place.code + 148#64 := by
    rw [srcCPU]
    change cur.cpu.pc + 4#64 = _
    rw [pc, BitVec.add_assoc]
    rfl
  have sourceSP : source.cpu.reg 2 = start.place.stackBase := by rw [srcCPU]; exact state.general.stack
  obtain ⟨first, firstStep, firstCPU, firstMem⟩ := store_slot entry source (offset := 148) ⟨10, by decide⟩
    5 rfl rfl pc148 ⟨rfl,rfl⟩ sourceSP
  have pc150 : first.cpu.pc = start.place.code + 150#64 := by
    rw [firstCPU]
    change source.cpu.pc + 2#64 = _
    rw [pc148, BitVec.add_assoc]
    rfl
  obtain ⟨second, secondStep, secondCPU, secondMem⟩ := store_slot entry first (offset := 150)
    ⟨11, by decide⟩ 23 rfl rfl pc150 ⟨rfl,rfl⟩ (by rw [firstCPU]; exact sourceSP)
  have pc152 : second.cpu.pc = start.place.code + 152#64 := by
    rw [secondCPU]
    change first.cpu.pc + 2#64 = _
    rw [pc150, BitVec.add_assoc]
    rfl
  obtain ⟨args, moved, argsCPU, argsMem⟩ := crc_args_linked.replay entry second pc152
  have pc156 : args.cpu.pc = start.place.code + 156#64 := by
    simp only [argsCPU, sequence, crcArgs, List.foldl_cons, List.foldl_nil, Operation.apply, Operation.width,
      CPU.put, CPU.advance, pc152, BitVec.add_assoc]
    rfl
  have callee : args.cpu.pc + ((-1884 : BitVec 21).signExtend 64) = crcBase start.place.code := by
    rw [pc156]
    unfold crcBase
    have offset : (-1884 : BitVec 21).signExtend 64 = -1884#64 := by decide +kernel
    rw [offset]
    bv_omega
  have even : (crcBase start.place.code).toNat % 2 = 0 := by have h := crc_base_aligned entry; omega
  have aligned : Sail.BitVec.access (args.cpu.pc + ((-1884 : BitVec 21).signExtend 64)) 0 = 0#1 := by
    rw [callee]
    exact Snappy.ReadLength.RISCV64.pcEven_of_mod even
  obtain ⟨after, jump, called, callMem⟩ := registerAt entry args (site := reviewed 156)
    rfl rfl pc156 rfl rfl rfl (callRegisters entry args (-1884) aligned)
  have afterReg (r : Reg) (a : r ≠ 1#5) (b : r ≠ 5#5) (c : r ≠ 10#5) (d : r ≠ 11#5) :
      after.cpu.reg r = cur.cpu.reg r := by
    rw [called, argsCPU, secondCPU, firstCPU, srcCPU]
    simp [sequence, crcArgs, sourceOp, Operation.apply, Operation.destination, Operation.width, CPU.reg,
      CPU.put, CPU.advance, a, b, c, d]
  have sourceWord : source.cpu.reg 5 = chunkAddress start.place position := by
    rw [srcCPU]
    change cur.cpu.reg 9 + cur.cpu.reg 21 = _
    rw [state.general.payload, state.position]
    rfl
  have countWord : first.cpu.reg 23 = BitVec.ofNat 64 width := by
    rw [firstCPU, srcCPU]
    exact count
  have placeData : after.memory = (cur.memory.write64 (start.place.stackAt 80)
      (chunkAddress start.place position)).write64 (start.place.stackAt 88) (BitVec.ofNat 64 width) := by
    rw [callMem, argsMem, secondMem, firstMem, srcMem, sourceWord, countWord]
    rfl
  have stackArg : after.cpu.reg 10 = start.place.stackAt 80 := by
    rw [called, argsCPU, secondCPU, firstCPU, srcCPU]
    change cur.cpu.reg 2 + (Snappy.GetUncompressedLength.RISCV64.stackArgImmediate 20).signExtend 64 = _
    rw [state.general.stack]
    rfl
  have outputArg : after.cpu.reg 11 = start.place.stackAt 96 := by
    rw [called, argsCPU, secondCPU, firstCPU, srcCPU]
    change cur.cpu.reg 2 + (Snappy.GetUncompressedLength.RISCV64.stackArgImmediate 24).signExtend 64 = _
    rw [state.general.stack]
    rfl
  have argument : CRCReady start after position width := by
    refine ⟨by rw [called, callee], ?_, stackArg, outputArg, ?_, ?_, fits⟩
    · rw [called]
      change args.cpu.pc + 4#64 = _
      rw [pc156, BitVec.add_assoc]
      rfl
    · rw [placeData]
      unfold Placement.stackAt
      rw [write64_read64_slot _ _ _ 80 88 (by decide) (by decide) (by decide) (by decide), write64_read64_same, ite_eq_right (by decide : (80 : Nat) ≠ 88)]
    · rw [placeData, write64_read64_same, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := entry.source_length; omega)]
  refine ⟨after, ?_, argument, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_, placeData⟩
  · exact (((calcSource.append (.step firstStep (.step secondStep (.done _)))).append moved).append
      (.step jump (.done _)))
  · exact ⟨(afterReg 2 (by decide) (by decide) (by decide) (by decide)).trans state.general.stack,
      (afterReg 9 (by decide) (by decide) (by decide) (by decide)).trans state.general.payload,
      (afterReg 18 (by decide) (by decide) (by decide) (by decide)).trans state.general.count,
      (afterReg 19 (by decide) (by decide) (by decide) (by decide)).trans state.general.scratch,
      (afterReg 20 (by decide) (by decide) (by decide) (by decide)).trans state.general.output⟩
  · exact (afterReg 21 (by decide) (by decide) (by decide) (by decide)).trans state.position
  · exact (afterReg 22 (by decide) (by decide) (by decide) (by decide)).trans state.cursor
  · exact (afterReg 24 (by decide) (by decide) (by decide) (by decide)).trans state.compressed
  · exact afterReg 23 (by decide) (by decide) (by decide) (by decide)
  · intro r fixed
    exact afterReg r (fixed.ne (by decide)) (fixed.ne (by decide)) (fixed.ne (by decide)) (fixed.ne (by decide))

end Snappy.FrameCompress.RISCV64

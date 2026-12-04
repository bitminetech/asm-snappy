import SnappyProofs.FrameCompress.RISCV64RawGeometry
import SnappyProofs.FrameCompress.RISCV64StackRows

noncomputable section

set_option maxRecDepth 19000
set_option maxHeartbeats 12000000
set_option linter.unusedSimpArgs false

namespace Snappy.FrameCompress.RISCV64
open LeanRV64D LeanRV64D.Functions SnappyProofs.RISCV64Scalar
open Snappy.Compress.RISCV64
open Snappy.ReadLength.RISCV64 (Event pcEven_of_mod)
open SnappyProofs.ARM64Memory

private def encoderArgs : List Operation := [.cStackAddress 2 20, .addImm 11 19 8, .cStackAddress 4 26]

private theorem encoderArgs_linked : Linear 196 encoderArgs :=
  .step (reviewed 196) rfl rfl rfl rfl (.step (reviewed 198) rfl rfl rfl rfl
    (.step (reviewed 202) rfl rfl rfl rfl (.stop _)))

def rawArgsTrace (p : Placement) : List Event :=
  [Snappy.ReadLength.RISCV64.site p.code 194 2 [⟨.write,p.stackAt 104,8⟩]] ++
  linearTrace p.code 196 encoderArgs ++ [Snappy.ReadLength.RISCV64.site p.code 204 4]

theorem prepare_raw {start : Invocation} {image : Encoder.Image} (entry : Entry image start) (cur : Cursor start)
    {position cursor width : Nat} (pc : cur.cpu.pc = start.place.code + 194#64)
    (state : LoopRegisters start.place cur.cpu position cursor)
    (descriptor : cur.memory.read64 (start.place.stackAt 80) = chunkAddress start.place position)
    (count : (cur.memory.read64 (start.place.stackAt 88)).toNat = width)
    (pointer : cur.cpu.reg 10 = rawTarget start.place width)
    (size : 0 < width ∧ width ≤ 65536) (fits : position + width ≤ start.place.bytes.length)
    (space : ProducesOutput start.place) :
    ∃ after : Cursor start, Path start.place.code (rawArgsTrace start.place) cur.machine after.machine ∧
      RawReady start after position width ∧ LoopRegisters start.place after.cpu position cursor ∧
      after.memory = cur.memory.write64 (start.place.stackAt 104) (rawTarget start.place width) ∧
      (∀ r : Reg, r ≠ 1#5 → r ≠ 10#5 → r ≠ 11#5 → r ≠ 12#5 → after.cpu.reg r = cur.cpu.reg r) := by
  obtain ⟨saved, save, view, savedMem⟩ := store_slot entry cur (offset := 194) ⟨13, by decide⟩
    10 rfl rfl pc ⟨rfl,rfl⟩ state.general.stack
  have pc196 : saved.cpu.pc = start.place.code + 196#64 := by
    rw [view]
    change cur.cpu.pc + 2#64 = _
    rw [pc, BitVec.add_assoc]
    rfl
  obtain ⟨args, moved, argsCPU, argsMem⟩ := encoderArgs_linked.replay entry saved pc196
  have pc204 : args.cpu.pc = start.place.code + 204#64 := by
    simp only [argsCPU, sequence, encoderArgs, List.foldl_cons, List.foldl_nil, Operation.apply, Operation.width,
      CPU.advance, CPU.put, pc196, BitVec.add_assoc]
    rfl
  have callee : args.cpu.pc + ((-1820 : BitVec 21).signExtend 64) = blockBase start.place.code := by
    rw [pc204]
    unfold blockBase
    have offset : (-1820 : BitVec 21).signExtend 64 = -1820#64 := by decide +kernel
    rw [offset]
    bv_omega
  have alignment : (blockBase start.place.code).toNat % 2 = 0 := by
    unfold blockBase
    rw [BitVec.sub_eq_add_neg, BitVec.toNat_add, Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 2 ^ 64), Nat.add_mod]
    have keeps := entry.alignment.1
    change (start.place.code.toNat % 2 + 0) % 2 = 0
    omega
  have aligned : Sail.BitVec.access (args.cpu.pc + ((-1820 : BitVec 21).signExtend 64)) 0 = 0#1 := by
    rw [callee]
    exact pcEven_of_mod alignment
  obtain ⟨after, jump, called, callMem⟩ := registerAt entry args (site := reviewed 204)
    rfl rfl pc204 rfl rfl rfl (callRegisters entry args (-1820) aligned)
  have mem : after.memory = cur.memory.write64 (start.place.stackAt 104) (rawTarget start.place width) := by
    rw [callMem, argsMem, savedMem, pointer]
    rfl
  have stable (r : Reg) (x : r ≠ 1#5) (a : r ≠ 10#5) (b : r ≠ 11#5) (c : r ≠ 12#5) :
      after.cpu.reg r = cur.cpu.reg r := by
    rw [called, argsCPU, view]
    simp [sequence, encoderArgs, Operation.apply, Operation.width, Operation.destination, CPU.reg, CPU.put, CPU.advance,
      x, a, b, c]
  have stack : after.cpu.reg 2 = start.place.stackBase := (stable 2 (by decide) (by decide) (by decide) (by decide)).trans state.general.stack
  have argsWords : after.cpu.reg 10 = start.place.stackAt 80 ∧
      after.cpu.reg 11 = start.place.scratch.base + 8#64 ∧ after.cpu.reg 12 = start.place.stackAt 104 := by
    rw [called, argsCPU, view]
    constructor
    · change cur.cpu.reg 2 + (Snappy.GetUncompressedLength.RISCV64.stackArgImmediate 20).signExtend 64 = _
      rw [state.general.stack]
      rfl
    · constructor
      · change cur.cpu.reg 19 + (8#12).signExtend 64 = _
        rw [state.general.scratch]
        rfl
      · change cur.cpu.reg 2 + (Snappy.GetUncompressedLength.RISCV64.stackArgImmediate 26).signExtend 64 = _
        rw [state.general.stack]
        rfl
  have info : RawReady start after position width := by
    refine ⟨by rw [called, callee], ?_, stack, argsWords, ?_, ?_, ?_, size, fits, space⟩
    · rw [called]
      change args.cpu.pc + 4#64 = _
      rw [pc204, BitVec.add_assoc]
      rfl
    · rw [mem]
      unfold Placement.stackAt
      rw [write64_read64_slot _ _ _ 80 104 (by decide) (by decide) (by decide) (by decide),
        ite_eq_right (by decide : (80 : Nat) ≠ 104)]
      exact descriptor
    · rw [mem]
      unfold Placement.stackAt
      rw [write64_read64_slot _ _ _ 88 104 (by decide) (by decide) (by decide) (by decide),
        ite_eq_right (by decide : (88 : Nat) ≠ 104)]
      exact count
    · rw [mem, write64_read64_same]
  refine ⟨after, ((Path.step save (.done _)).append moved).append (.step jump (.done _)), info,
    ⟨⟨stack, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩, mem, stable⟩
  · exact (stable 9 (by decide) (by decide) (by decide) (by decide)).trans state.general.payload
  · exact (stable 18 (by decide) (by decide) (by decide) (by decide)).trans state.general.count
  · exact (stable 19 (by decide) (by decide) (by decide) (by decide)).trans state.general.scratch
  · exact (stable 20 (by decide) (by decide) (by decide) (by decide)).trans state.general.output
  · exact (stable 21 (by decide) (by decide) (by decide) (by decide)).trans state.position
  · exact (stable 22 (by decide) (by decide) (by decide) (by decide)).trans state.cursor
  · exact (stable 24 (by decide) (by decide) (by decide) (by decide)).trans state.compressed

end Snappy.FrameCompress.RISCV64

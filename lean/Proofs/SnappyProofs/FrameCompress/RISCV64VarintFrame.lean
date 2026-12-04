import SnappyProofs.FrameCompress.RISCV64VarintLoop
import SnappyProofs.FrameCompress.RISCV64ChunkGate
import SnappyProofs.FrameCompress.EthLibPreamble

noncomputable section

set_option maxRecDepth 18000
set_option maxHeartbeats 11000000
set_option linter.unusedSimpArgs false

namespace Snappy.FrameCompress.RISCV64
open LeanRV64D LeanRV64D.Functions SnappyProofs.RISCV64Scalar
open Snappy.Compress.RISCV64
open Snappy.ReadLength.RISCV64 (Event Region containsOffset)
open Snappy.FrameCompress (preamble)

def preambleAt (p : Placement) : Addr := p.scratch.base + 32776#64

def varintSetup : List Operation := [.cMv 10 24, .cMv 5 23]

theorem varintSetup_linked : Linear 160 varintSetup :=
  .step (reviewed 160) rfl rfl rfl rfl (.step (reviewed 162) rfl rfl rfl rfl (.stop _))

theorem scratch_native {s : Invocation} {image : Encoder.Image} (entry : Entry image s)
    (ok : ProducesOutput s.place) :
    (⟨s.place.scratch.base + 8#64, 109264⟩ : Region).valid := by
  have bound := entry.native s.place.scratch (by simp)
  have ext := entry.scratchGeometric
  have enough := ok.1
  unfold NativeExtent at bound
  change (s.place.scratch.base + 8#64).toNat + 109264 ≤ 2 ^ 64
  rw [BitVec.toNat_add]
  change (s.place.scratch.base.toNat + 8) % 2 ^ 64 + 109264 ≤ 2 ^ 64
  omega

theorem scratch_preamble_bytes {s : Invocation} {image : Encoder.Image} (entry : Entry image s)
    (ok : ProducesOutput s.place) {i : Nat} (tiny : i < 3) :
    Writable s.place (preambleAt s.place + BitVec.ofNat 64 i) 1 := by
  have owns := containsOffset (scratch_native entry ok) (offset := 32768 + i) (width := 1)
    (by change 32768 + i + 1 ≤ 109264; omega) (by decide)
  have address : preambleAt s.place + BitVec.ofNat 64 i =
      s.place.scratch.base + 8#64 + BitVec.ofNat 64 (32768 + i) := by
    unfold preambleAt
    have offset : 8#64 + BitVec.ofNat 64 32768 = 32776#64 := by decide +kernel
    have joined : s.place.scratch.base + 8#64 + BitVec.ofNat 64 32768 =
        s.place.scratch.base + 32776#64 := by rw [BitVec.add_assoc, offset]
    simp only [BitVec.ofNat_add, ← BitVec.add_assoc, joined]
  rw [address]
  exact .inr (.inr (.inr ⟨ok, owns⟩))

theorem varintWrite_frame (memory : Memory) (start : Addr) (data : List UInt8) (a : Addr)
    (apart : ∀ i < data.length, a ≠ start + BitVec.ofNat 64 i) :
    (writeVarint memory start data).cells a = memory.cells a := by
  induction data generalizing memory start with
  | nil => rfl
  | cons head tail ih =>
    unfold writeVarint
    have letter : a ≠ start := by simpa using apart 0 (by simp)
    have other (i : Nat) (hi : i < tail.length) : a ≠ start + 1#64 + BitVec.ofNat 64 i := by
      rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat]
      exact apart (1 + i) (by simp; omega)
    exact (ih (memory.write8 start head.toBitVec) (start + 1#64) other).trans (by simp [Arm64.Memory.write8, letter])

structure PreambleDone (s : Invocation) (before after : Cursor s) (width : Nat) : Prop where
  pc : after.cpu.pc = s.place.code + 194#64
  cursor : after.cpu.reg 10 = preambleAt s.place + BitVec.ofNat 64 (preamble width).length
  bytes : after.memory = writeVarint before.memory (preambleAt s.place) (preamble width)
  kept : OtherVarintRegs before.cpu after.cpu

theorem write_preamble {s : Invocation} {image : Encoder.Image} (entry : Entry image s) (cur : Cursor s)
    {position cursor width : Nat} (pc : cur.cpu.pc = s.place.code + 160#64)
    (state : LoopRegisters s.place cur.cpu position cursor)
    (count : cur.cpu.reg 23 = BitVec.ofNat 64 width) (chunk : width ≤ 65536)
    (space : ProducesOutput s.place) :
    ∃ finish : Cursor s,
      Path s.place.code (linearTrace s.place.code 160 varintSetup ++ scheduleVarint s.place 3 width (preambleAt s.place))
        cur.machine finish.machine ∧
      PreambleDone s cur finish width := by
  obtain ⟨head, moved, headCPU, mem⟩ := varintSetup_linked.replay entry cur pc
  have ready : head.cpu.pc = s.place.code + 164#64 := by
    rw [headCPU]
    change cur.cpu.pc + 2#64 + 2#64 = _
    rw [pc, BitVec.add_assoc, BitVec.add_assoc]
    rfl
  have dest : head.cpu.reg 10#5 = preambleAt s.place := by
    rw [headCPU]
    exact state.compressed
  have n : (head.cpu.reg 5#5).toNat = width := by
    rw [headCPU]
    change (cur.cpu.reg 23).toNat = _
    rw [count, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  obtain ⟨finish, executes, _, result⟩ := varintLoop entry 3 head ready (by rw [n]; omega) (by decide)
    (fun i hi => dest.symm ▸ scratch_preamble_bytes entry space hi)
  have trace : Path s.place.code (scheduleVarint s.place 3 width (preambleAt s.place)) head.machine finish.machine := by
    simpa only [n, dest] using executes
  refine ⟨finish, moved.append trace, ⟨result.pc, ?_, ?_, ?_⟩⟩
  · have pointer := result.cursor
    rw [dest, n] at pointer
    exact pointer
  · have bytes := result.bytes
    rw [dest, n, mem] at bytes
    exact bytes
  · intro r not5 not6 not10
    rw [result.registers r not5 not6 not10, headCPU]
    simp [sequence, varintSetup, Operation.apply, Operation.destination, Operation.width, CPU.reg, CPU.put, CPU.advance,
      not5, not10]

end Snappy.FrameCompress.RISCV64

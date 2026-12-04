import SnappyProofs.Compress.RISCV64VarintLoop
import SnappyProofs.Compress.RISCV64OutputGate
import SnappyProofs.Compress.RISCV64ChunkPack

noncomputable section

set_option maxHeartbeats 6000000
set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false

namespace Snappy.Compress.RISCV64

open LeanRV64D LeanRV64D.Functions SnappyProofs.RISCV64Scalar
open Snappy.ReadLength.RISCV64 (Event Region containsOffset)
open Snappy.GetUncompressedLength.RISCV64 (byteOffsetNat)
open EthLib.Networking.Encoding.Varint

def prefixBytes (p : Placement) : List UInt8 := encodeAux p.bytes.length 5

theorem payloadValid {start : Invocation} {raw : Encoder.Image} (entry : Entry raw start)
    (enough : 24 < start.place.outputCapacity) : start.place.outputPayload.valid := by
  have valid : start.place.output.base.toNat + start.place.output.size ≤ 2 ^ 64 :=
    entry.valid start.place.output (by simp)
  have capacity := entry.outputGeometric.2
  have base : start.place.outputPayload.base.toNat = start.place.output.base.toNat + 24 := by
    change (start.place.output.base + BitVec.ofNat 64 24).toNat = _
    exact byteOffsetNat (entry.valid start.place.output (by simp)) (by omega)
  change start.place.outputPayload.base.toNat + (start.place.outputCapacity - 24) ≤ 2 ^ 64
  rw [base]
  omega

theorem prefixSlots {start : Invocation} {raw : Encoder.Image} (entry : Entry raw start)
    (allowed : ProducesOutput start.place) :
    ∀ i < 5, Writable start.place (start.place.outputPayload.base + BitVec.ofNat 64 i) 1 := by
  have enough := allowed.2.2
  have minimum : 56 ≤ requiredCapacity start.place := by unfold requiredCapacity; omega
  have valid := payloadValid entry (by omega)
  intro i small
  exact .inr (.inr (.inl ⟨allowed, containsOffset valid (by
    change i + 1 ≤ start.place.outputCapacity - 24
    omega) (by decide)⟩))

def prefixSchedule (p : Placement) : List Event :=
  varintStartTrace p ++ scheduleVarint p 5 p.bytes.length p.outputPayload.base ++
    [Snappy.ReadLength.RISCV64.site p.code 124 2 [⟨.write, p.stackAt 80, 8⟩],
     Snappy.ReadLength.RISCV64.site p.code 126 2]

def initialCursor (p : Placement) : Addr := p.outputPayload.base + BitVec.ofNat 64 (prefixBytes p).length

def prefixMemory (p : Placement) (memory : Memory) : Memory :=
  (writeVarint memory p.outputPayload.base (prefixBytes p)).write64 (p.stackAt 80) (initialCursor p)

theorem makePrefix {start : Invocation} {raw : Encoder.Image} (entry : Entry raw start) (cur : Cursor start)
    (pc74 : cur.cpu.pc = start.place.code + 74#64) (regs : SuccessRegisters start.place cur.cpu)
    (allowed : ProducesOutput start.place) :
    ∃ after : Cursor start, Encoder.Path wrapperImage start.place.code (prefixSchedule start.place)
      cur.machine after.machine ∧ after.cpu.pc = start.place.code + 128#64 ∧
      SuccessRegisters start.place after.cpu ∧ after.cpu.reg 21 = 0 ∧ Untouched cur.cpu after.cpu ∧
      after.memory = prefixMemory start.place cur.memory := by
  obtain ⟨started, initialRun, initialPC, out, count, others, initialMem⟩ := varintStart entry cur pc74 regs
  have n : (started.cpu.reg 5#5).toNat = start.place.bytes.length := by
    have exactWord : started.cpu.reg 5#5 = BitVec.ofNat 64 start.place.bytes.length := count
    rw [exactWord, BitVec.toNat_ofNat, Nat.mod_eq_of_lt entry.inputGeometric.2.2.2.2]
  have bound : (started.cpu.reg 5).toNat < 128 ^ 5 := by
    change (started.cpu.reg 5#5).toNat < _
    rw [n]
    have below : start.place.bytes.length < 2 ^ 32 := allowed.1
    omega
  have outputArg : started.cpu.reg 10#5 = start.place.outputPayload.base := out
  have destination i (hi : i < 5) : Writable start.place (started.cpu.reg 10 + BitVec.ofNat 64 i) 1 := by
    change Writable start.place (started.cpu.reg 10#5 + BitVec.ofNat 64 i) 1
    rw [outputArg]
    exact prefixSlots entry allowed i hi
  obtain ⟨encoded, encodeRun, _, summary⟩ := varintLoop entry 5 started initialPC bound (by decide) destination
  have trace : scheduleVarint start.place 5 (started.cpu.reg 5#5).toNat (started.cpu.reg 10#5) =
      scheduleVarint start.place 5 start.place.bytes.length start.place.outputPayload.base := by
    rw [n, outputArg]
  have cursor : encoded.cpu.reg 10#5 = initialCursor start.place := by
    rw [summary.cursor, outputArg, n]
    rfl
  have prefixRAM : encoded.memory = writeVarint cur.memory start.place.outputPayload.base (prefixBytes start.place) := by
    rw [summary.bytes, initialMem, outputArg, n]
    rfl
  have pc124 : encoded.cpu.pc = start.place.code + 124#64 := summary.pc
  have kept (r : Reg) (five : r ≠ 5#5) (six : r ≠ 6#5) (ten : r ≠ 10#5) :
      encoded.cpu.reg r = cur.cpu.reg r :=
    (summary.registers r five six ten).trans (others r five six ten)
  have sp : encoded.cpu.reg 2 = start.place.stackBase :=
    (kept 2 (by decide) (by decide) (by decide)).trans regs.stack
  obtain ⟨stored, step124, storedCPU, storedRAM⟩ := resolvedStackStore entry encoded (site := reviewed 124)
    rfl pc124 10 10 sp ⟨rfl, rfl⟩
  have pc126 : stored.cpu.pc = start.place.code + 126#64 := by
    simp [storedCPU, CPU.advance, pc124, BitVec.add_assoc]
  obtain ⟨after, step126, afterCPU, afterRAM⟩ := registerAt entry stored (site := reviewed 126)
    rfl rfl pc126 rfl rfl rfl (retire_C_LI stored.machine stored.cpu stored.registers 21 0)
  have preserved (r : Reg) (a : r ≠ 5#5) (b : r ≠ 6#5) (c : r ≠ 10#5) (d : r ≠ 21#5) :
      after.cpu.reg r = cur.cpu.reg r := by
    have eq : after.cpu.reg r = encoded.cpu.reg r := by
      simp [afterCPU, storedCPU, CPU.advance, CPU.put, CPU.reg, d]
    exact eq.trans (kept r a b c)
  refine ⟨after, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold prefixSchedule
    rw [← trace]
    exact (initialRun.append encodeRun).append (.next step124 (.next step126 (.done _)))
  · simp [afterCPU, CPU.advance, CPU.put, pc126, BitVec.add_assoc]
  · exact ⟨(preserved 2 (by decide) (by decide) (by decide) (by decide)).trans regs.stack,
      (preserved 9 (by decide) (by decide) (by decide) (by decide)).trans regs.payload,
      (preserved 18 (by decide) (by decide) (by decide) (by decide)).trans regs.count,
      (preserved 19 (by decide) (by decide) (by decide) (by decide)).trans regs.scratch,
      (preserved 20 (by decide) (by decide) (by decide) (by decide)).trans regs.output⟩
  · rw [afterCPU]
    rfl
  · intro r stable
    exact preserved r (stableApart stable (by decide : (5#5 : Reg) ∈ changedRegisters))
      (stableApart stable (by decide : (6#5 : Reg) ∈ changedRegisters))
      (stableApart stable (by decide : (10#5 : Reg) ∈ changedRegisters))
      (stableApart stable (by decide : (21#5 : Reg) ∈ changedRegisters))
  · rw [afterRAM, storedRAM, prefixRAM]
    change (writeVarint cur.memory start.place.outputPayload.base (prefixBytes start.place)).write64
      (start.place.stackAt 80) (encoded.cpu.reg 10#5) = _
    rw [cursor]
    rfl

end Snappy.Compress.RISCV64

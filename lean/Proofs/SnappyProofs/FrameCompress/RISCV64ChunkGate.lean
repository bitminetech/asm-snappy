import SnappyProofs.FrameCompress.RISCV64Identifier

noncomputable section

set_option maxRecDepth 15000
set_option maxHeartbeats 9000000
set_option linter.unusedSimpArgs false

namespace Snappy.FrameCompress.RISCV64
open LeanRV64D LeanRV64D.Functions SnappyProofs.RISCV64Scalar
open Snappy.Compress.RISCV64
open Snappy.ReadLength.RISCV64 (Event)

def nextWidth (p : Placement) (position : Nat) : Nat := min (p.bytes.length - position) 65536

structure LoopRegisters (p : Placement) (s : CPU) (position cursor : Nat) : Prop where
  general : GateRegisters p s
  position : s.reg 21 = BitVec.ofNat 64 position
  cursor : s.reg 22 = p.output.base + BitVec.ofNat 64 cursor
  compressed : s.reg 24 = p.scratch.base + 32776#64

theorem first_loop {start : Invocation} {before after : Cursor start} (begun : Begun start before after) :
    LoopRegisters start.place after.cpu 0 34 :=
  ⟨begun.registers, begun.position, begun.cursor, begun.compressed⟩

theorem loop_test {start : Invocation} {raw : Encoder.Image} (entry : Entry raw start)
    (cur : Cursor start) {position cursor : Nat}
    (pc : cur.cpu.pc = start.place.code + 128#64)
    (ready : LoopRegisters start.place cur.cpu position cursor) (fits : position ≤ start.place.bytes.length) :
    ∃ after : Cursor start, Retires start.place.code (Snappy.ReadLength.RISCV64.site start.place.code 128 4)
      cur.machine after.machine ∧
      after.cpu.pc = start.place.code + (if start.place.bytes.length ≤ position then 418#64 else 132#64) ∧
      after.cpu.gprs = cur.cpu.gprs ∧ after.memory = cur.memory := by
  obtain ⟨after, step, view, memory⟩ := branch_row entry cur (offset := 128) (target := 418)
    21 18 290 .BGEU rfl rfl pc ⟨rfl,rfl⟩ (by decide +kernel) (by decide)
  have source := entry.source_length
  have cond : branchTaken .BGEU (cur.cpu.reg 21) (cur.cpu.reg 18) =
      decide (start.place.bytes.length ≤ position) := by
    change decide ((cur.cpu.reg 18).toNat ≤ (cur.cpu.reg 21).toNat) = _
    rw [ready.position, ready.general.count, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    simp only [Nat.mod_eq_of_lt (by omega : start.place.bytes.length < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : position < 2 ^ 64)]
  refine ⟨after, step, ?_, ?_, memory⟩
  · rw [view, cond]
    by_cases doneYet : start.place.bytes.length ≤ position <;> simp [doneYet]
  · rw [view]

private def widthOps : List Operation := [.sub 23 18 21, .cUpper 5 16]

private theorem widthOps_linked : Linear 132 widthOps :=
  .step (reviewed 132) rfl rfl rfl rfl (.step (reviewed 136) rfl rfl rfl rfl (.stop _))

private theorem clampOp : Linear 142 [.cMv 23 5] :=
  .step (reviewed 142) rfl rfl rfl rfl (.stop _)

def widthTrace (p : Placement) (position : Nat) : List Event :=
  linearTrace p.code 132 widthOps ++ [Snappy.ReadLength.RISCV64.site p.code 138 4] ++
    if p.bytes.length - position < 65536 then [] else [Snappy.ReadLength.RISCV64.site p.code 142 2]

theorem chunk_width {start : Invocation} {raw : Encoder.Image} (entry : Entry raw start) (cur : Cursor start)
    {position cursor : Nat} (pc : cur.cpu.pc = start.place.code + 132#64)
    (state : LoopRegisters start.place cur.cpu position cursor) (more : position < start.place.bytes.length) :
    ∃ after : Cursor start, Path start.place.code (widthTrace start.place position) cur.machine after.machine ∧
      after.cpu.pc = start.place.code + 144#64 ∧ after.cpu.reg 23 = BitVec.ofNat 64 (nextWidth start.place position) ∧
      (∀ r : Reg, r ≠ 5#5 → r ≠ 23#5 → after.cpu.reg r = cur.cpu.reg r) ∧ after.memory = cur.memory := by
  obtain ⟨computed, linear, result, mem⟩ := widthOps_linked.replay entry cur pc
  have pc138 : computed.cpu.pc = start.place.code + 138#64 := by
    rw [result]
    change cur.cpu.pc + 4#64 + 2#64 = _
    rw [pc, BitVec.add_assoc]
    bv_omega
  have available : computed.cpu.reg 23 = BitVec.ofNat 64 (start.place.bytes.length - position) := by
    rw [result]
    change cur.cpu.reg 18 - cur.cpu.reg 21 = _
    rw [state.general.count, state.position]
    apply BitVec.eq_of_toNat_eq
    have lengthBound := entry.source_length
    have input : (BitVec.ofNat 64 start.place.bytes.length).toNat = start.place.bytes.length := by
      simp [Nat.mod_eq_of_lt (by omega : start.place.bytes.length < 2 ^ 64)]
    have pos : (BitVec.ofNat 64 position).toNat = position := by
      simp [Nat.mod_eq_of_lt (by omega : position < 2 ^ 64)]
    have le : BitVec.ofNat 64 position ≤ BitVec.ofNat 64 start.place.bytes.length := by
      change (BitVec.ofNat 64 position).toNat ≤ (BitVec.ofNat 64 start.place.bytes.length).toNat
      rw [pos, input]
      omega
    rw [BitVec.toNat_sub_of_le le, input, pos, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have maxChunk : computed.cpu.reg 5 = 65536#64 := by
    rw [result]
    change ((16#6).signExtend 20 ++ 0#12).signExtend 64 = _
    decide +kernel
  have decision : branchTaken .BLTU (computed.cpu.reg 23) (computed.cpu.reg 5) =
      decide (start.place.bytes.length - position < 65536) := by
    change decide ((computed.cpu.reg 23).toNat < (computed.cpu.reg 5).toNat) = _
    rw [available, maxChunk, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := entry.source_length; omega)]
    rfl
  obtain ⟨tested, compare, view, testMem⟩ := branch_row entry computed (offset := 138) (target := 144)
    23 5 6 .BLTU rfl rfl pc138 ⟨rfl,rfl⟩ (by decide +kernel) (by decide)
  have keep (r : Reg) (not5 : r ≠ 5#5) (not23 : r ≠ 23#5) : tested.cpu.reg r = cur.cpu.reg r := by
    rw [view]
    change computed.cpu.reg r = cur.cpu.reg r
    rw [result]
    simp [widthOps, sequence, Operation.apply, Operation.width, Operation.destination, CPU.reg, CPU.put, CPU.advance, not5, not23]
  by_cases short : start.place.bytes.length - position < 65536
  · refine ⟨tested, ?_, ?_, ?_, keep, testMem.trans mem⟩
    · simpa [widthTrace, short] using linear.append (.step compare (.done _))
    · rw [view, decision]
      simp [short]
    · rw [view]
      change computed.cpu.reg 23 = _
      rw [available, nextWidth, Nat.min_eq_left (by omega)]
  · have pc142 : tested.cpu.pc = start.place.code + 142#64 := by
      rw [view, decision]
      simp [short]
    obtain ⟨finish, clamp, post, rest⟩ := clampOp.replay entry tested pc142
    refine ⟨finish, ?_, ?_, ?_, ?_, rest.trans (testMem.trans mem)⟩
    · simpa [widthTrace, short, linearTrace, Operation.width] using linear.append (.step compare clamp)
    · rw [post]
      change tested.cpu.pc + 2#64 = _
      rw [pc142, BitVec.add_assoc]
      rfl
    · rw [post]
      change tested.cpu.reg 5 = _
      rw [view]
      change computed.cpu.reg 5 = _
      rw [maxChunk, nextWidth, Nat.min_eq_right (by omega)]
    · intro r no5 no23
      rw [post]
      simpa [sequence, Operation.apply, Operation.width, Operation.destination, CPU.reg, CPU.put, CPU.advance, no23]
        using keep r no5 no23

end Snappy.FrameCompress.RISCV64

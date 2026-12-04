import SnappyProofs.FrameUncompress.RISCV64LocalRows
import SnappyProofs.RISCV64Control

noncomputable section

namespace Snappy.FrameUncompress.RISCV64

open LeanRV64D LeanRV64D.Functions SnappyProofs.RISCV64Scalar
open Snappy.ReadLength.RISCV64 (site)

theorem branchRow {start : Invocation} (entry : Entry start) (before : Cursor start)
    {offset target : Nat} (left right : Reg) (imm : BitVec 13) (op : bop)
    (row : AtRow offset 4 (.BTYPE (imm, .Regidx right, .Regidx left, op)))
    (pc : before.cpu.pc = start.place.code + BitVec.ofNat 64 offset)
    (lands : BitVec.ofNat 64 offset + imm.signExtend 64 = BitVec.ofNat 64 target) (even : target % 2 = 0) :
    let value := branchTaken op (before.cpu.reg left) (before.cpu.reg right)
    let next := start.place.code + BitVec.ofNat 64 (if value then target else offset + 4)
    ∃ after : Cursor start, Retires start.place.code (site start.place.code offset 4) before.machine after.machine ∧
      after.cpu = { before.cpu with pc := next } ∧ after.memory = before.memory := by
  have branch : before.cpu.pc + imm.signExtend 64 = start.place.code + BitVec.ofNat 64 target := by
    rw [pc, BitVec.add_assoc, lands]
  have targetEven := offsetEven entry even
  rw [← branch] at targetEven
  have profile := before.profile entry
  have native := retire_BTYPE before.machine before.cpu before.registers left right imm op _
    profile.misaValue (by decide +kernel) targetEven
  obtain ⟨after, actual, view, memory⟩ := registerRow entry before row pc native rfl
  refine ⟨after, actual, ?_, memory⟩
  rw [view]
  have advance : (before.cpu.advance 4).pc = start.place.code + BitVec.ofNat 64 (offset + 4) :=
    advancedPC (offset := offset) (width := 4) pc rfl
  simp only [branch, advance]
  split <;> rfl

theorem subRow {start : Invocation} (entry : Entry start) (before : Cursor start) {offset : Nat}
    (destination left right : Reg) (row : AtRow offset 4 (.RTYPE (.Regidx right, .Regidx left, .Regidx destination, .SUB)))
    (pc : before.cpu.pc = start.place.code + BitVec.ofNat 64 offset) :
    ∃ after : Cursor start, Retires start.place.code (site start.place.code offset 4) before.machine after.machine ∧
      after.cpu = (before.cpu.put destination (before.cpu.reg left - before.cpu.reg right)).advance 4 ∧
      after.memory = before.memory := by
  have native : RegisterRetires before.machine 4 (.RTYPE (.Regidx right, .Regidx left, .Regidx destination, .SUB))
      ((before.cpu.put destination (before.cpu.reg left - before.cpu.reg right)).advance 4) := by
    apply retire_register_write _ _ before.registers
    exact run_RTYPE _ before.cpu (before.registers.next (before.cpu.advance 4).pc) destination left right .SUB
  exact registerRow entry before row pc native rfl

theorem liRow {start : Invocation} (entry : Entry start) (before : Cursor start) {offset : Nat}
    (destination : Reg) (imm : BitVec 6) (row : AtRow offset 2 (.C_LI (imm, .Regidx destination)))
    (pc : before.cpu.pc = start.place.code + BitVec.ofNat 64 offset) :
    ∃ after : Cursor start, Retires start.place.code (site start.place.code offset 2) before.machine after.machine ∧
      after.cpu = (before.cpu.put destination ((imm.signExtend 12).signExtend 64)).advance 2 ∧
      after.memory = before.memory :=
  registerRow entry before row pc (retire_C_LI before.machine before.cpu before.registers destination imm) rfl

end Snappy.FrameUncompress.RISCV64

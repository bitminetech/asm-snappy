import SnappyProofs.FrameUncompress.RISCV64Restore
import SnappyProofs.FrameUncompress.RISCV64JumpRows

noncomputable section

set_option maxRecDepth 4096

namespace Snappy.FrameUncompress.RISCV64

open LeanRV64D LeanRV64D.Functions SnappyProofs.RISCV64Scalar
open Snappy.ReadLength.RISCV64 (Event site)

structure StatusRow (offset : Nat) (value : BitVec 6) : Prop where
  literal : AtRow offset 2 (.C_LI (value, .Regidx 10))
  tail : offset + 2 = 476 ∨ ∃ immediate : BitVec 11,
    AtRow (offset + 2) 2 (.C_J immediate) ∧
    BitVec.ofNat 64 (offset + 2) + (shortDisplacement immediate).signExtend 64 = 476#64

theorem status0 : StatusRow 442 0 := ⟨⟨rfl, rfl, rfl, rfl⟩, .inr ⟨16, ⟨rfl, rfl, rfl, rfl⟩, rfl⟩⟩
theorem status1 : StatusRow 450 1 := ⟨⟨rfl, rfl, rfl, rfl⟩, .inr ⟨12, ⟨rfl, rfl, rfl, rfl⟩, rfl⟩⟩
theorem status2 : StatusRow 446 2 := ⟨⟨rfl, rfl, rfl, rfl⟩, .inr ⟨14, ⟨rfl, rfl, rfl, rfl⟩, rfl⟩⟩
theorem status4 : StatusRow 454 4 := ⟨⟨rfl, rfl, rfl, rfl⟩, .inr ⟨10, ⟨rfl, rfl, rfl, rfl⟩, rfl⟩⟩
theorem status5 : StatusRow 458 5 := ⟨⟨rfl, rfl, rfl, rfl⟩, .inr ⟨8, ⟨rfl, rfl, rfl, rfl⟩, rfl⟩⟩
theorem status6 : StatusRow 462 6 := ⟨⟨rfl, rfl, rfl, rfl⟩, .inr ⟨6, ⟨rfl, rfl, rfl, rfl⟩, rfl⟩⟩
theorem status7 : StatusRow 466 7 := ⟨⟨rfl, rfl, rfl, rfl⟩, .inr ⟨4, ⟨rfl, rfl, rfl, rfl⟩, rfl⟩⟩
theorem status8 : StatusRow 470 8 := ⟨⟨rfl, rfl, rfl, rfl⟩, .inr ⟨2, ⟨rfl, rfl, rfl, rfl⟩, rfl⟩⟩
theorem status9 : StatusRow 474 9 := ⟨⟨rfl, rfl, rfl, rfl⟩, .inl rfl⟩

def statusTrace (place : Placement) (offset : Nat) : List Event :=
  site place.code offset 2 :: if offset + 2 = 476 then [] else [site place.code (offset + 2) 2]

theorem statusReplay {start : Invocation} (entry : Entry start) (before : Cursor start)
    {offset : Nat} {value : BitVec 6} (row : StatusRow offset value)
    (pc : before.cpu.pc = start.place.code + BitVec.ofNat 64 offset) :
    ∃ after : Cursor start, Path start.place.code (statusTrace start.place offset) before.machine after.machine ∧
      after.cpu.pc = start.place.code + 476#64 ∧
      (∀ r : Reg, after.cpu.reg r = (before.cpu.put 10 (value.signExtend 64)).reg r) ∧
      after.memory = before.memory := by
  obtain ⟨lit, step, view, mem⟩ := liRow entry before 10 value row.literal pc
  have next : lit.cpu.pc = start.place.code + BitVec.ofNat 64 (offset + 2) := advancedPC (offset := offset) (width := 2) pc (by rw [view]; rfl)
  have extend : ∀ v : BitVec 6, (v.signExtend 12).signExtend 64 = v.signExtend 64 := by decide +kernel
  have registers (r : Reg) : lit.cpu.reg r = (before.cpu.put 10 (value.signExtend 64)).reg r := by rw [view, extend value]; rfl
  by_cases falls : offset + 2 = 476
  · have dst : lit.cpu.pc = start.place.code + 476#64 := by simpa only [falls] using next
    exact ⟨lit, by simpa only [statusTrace, ite_eq_left falls] using Path.step step (.done _), dst, registers, mem⟩
  · obtain ⟨imm, jump, lands⟩ := row.tail.resolve_left falls
    obtain ⟨out, stepOut, viewOut, memOut⟩ := jumpRow entry lit imm jump next (target := 476) lands (by decide)
    exact ⟨out, by simpa only [statusTrace, ite_eq_right falls] using Path.step step (Path.step stepOut (.done _)),
      congrArg CPU.pc viewOut, fun r => by rw [viewOut]; exact registers r,
      memOut.trans mem⟩

end Snappy.FrameUncompress.RISCV64

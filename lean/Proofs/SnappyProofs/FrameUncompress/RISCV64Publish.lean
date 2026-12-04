import SnappyProofs.FrameUncompress.RISCV64WordStore
import SnappyProofs.FrameUncompress.RISCV64ReturnStatus

noncomputable section

set_option maxRecDepth 4096

namespace Snappy.FrameUncompress.RISCV64

open LeanRV64D LeanRV64D.Functions SnappyProofs.RISCV64Scalar
open Snappy.ReadLength.RISCV64 (Event site containsOffset)
open Snappy.GetUncompressedLength.RISCV64 (byteOffsetNat)

def publishTrace (p : Placement) : List Event :=
  [site p.code 428 4 [⟨.write, p.consumed, 8⟩], site p.code 432 2,
   site p.code 434 4 [⟨.write, p.output + 8#64, 8⟩],
   site p.code 438 4 [⟨.write, p.output + 16#64, 8⟩]]

def publishMemory (p : Placement) (m : Memory) (used wanted : Addr) : Memory :=
  ((m.write64 p.consumed used).write64 (p.output + 8#64) 24#64).write64 (p.output + 16#64) wanted

theorem publishReplay {start : Invocation} (entry : Entry start) (before : Cursor start)
    (pc : before.cpu.pc = start.place.code + 428#64)
    (output : before.cpu.reg 20 = start.place.output)
    (consumed : before.cpu.reg 21 = start.place.consumed)
    (enough : 24 ≤ start.place.capacity) :
    ∃ after : Cursor start, Path start.place.code (publishTrace start.place) before.machine after.machine ∧
      after.cpu.pc = start.place.code + 442#64 ∧
      (∀ r : Reg, r ≠ 5 → after.cpu.reg r = before.cpu.reg r) ∧
      after.memory = publishMemory start.place before.memory (before.cpu.reg 22) (before.cpu.reg 19) := by
  have ownConsumed : start.place.consumedWord ∈ start.place.mutable := by simp [Placement.mutable]
  have ownOutput : start.place.outputBytes ∈ start.place.mutable := by simp [Placement.mutable]
  have consumedWord : start.place.consumedWord.contains start.place.consumed 8 := by
    simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, Placement.consumedWord] using
      containsOffset (entryMutable entry ownConsumed) (offset := 0) (width := 8) (by change 0 + 8 ≤ 8; decide) (by decide)
  have outputWord (offset : Nat) (fits : offset + 8 ≤ 24) :
      start.place.outputBytes.contains (start.place.output + BitVec.ofNat 64 offset) 8 :=
    containsOffset (entryMutable entry ownOutput) (offset := offset) (width := 8)
      (by change _ ≤ max 8 start.place.capacity; omega) (by decide)
  have aligned (offset : Nat) (within : offset < 24) (multiple : offset % 8 = 0) :
      (start.place.output + BitVec.ofNat 64 offset).toNat % 8 = 0 := by
    change (start.place.outputBytes.base + BitVec.ofNat 64 offset).toNat % 8 = 0
    rw [byteOffsetNat (entryMutable entry ownOutput) (by change offset < max 8 start.place.capacity; omega)]
    have h := entry.outputAlign
    change (start.place.output.toNat + offset) % 8 = 0
    omega
  let r0 : AtRow 428 4 (.STORE (0, .Regidx 22, .Regidx 21, 8)) := ⟨rfl, rfl, rfl, rfl⟩
  let r1 : AtRow 432 2 (.C_LI (24, .Regidx 5)) := ⟨rfl, rfl, rfl, rfl⟩
  let r2 : AtRow 434 4 (.STORE (8, .Regidx 5, .Regidx 20, 8)) := ⟨rfl, rfl, rfl, rfl⟩
  let r3 : AtRow 438 4 (.STORE (16, .Regidx 19, .Regidx 20, 8)) := ⟨rfl, rfl, rfl, rfl⟩
  obtain ⟨a, e0, v0, m0⟩ := wordStoreRow entry before 21 22 0 r0 pc (by decide) start.place.consumed
    (by rw [consumed]; simp) ownConsumed consumedWord entry.consumedAlign
  have aPC : a.cpu.pc = start.place.code + 432#64 := advancedPC (offset := 428) (width := 4) pc (by rw [v0]; rfl)
  obtain ⟨b, e1, v1, m1⟩ := liRow entry a 5 24 r1 aPC
  have bPC : b.cpu.pc = start.place.code + 434#64 := advancedPC (offset := 432) (width := 2) aPC (by rw [v1]; rfl)
  have preserved (r : Reg) (h : r ≠ 5) : b.cpu.reg r = before.cpu.reg r := by
    rw [v1, registerAdvance, v0, reg_put, ite_eq_right h]
    split
    · rename_i zero
      subst r
      exact (reg_zero before.cpu).symm
    · rfl
  have constant : b.cpu.reg 5 = 24#64 := by rw [v1]; rfl
  obtain ⟨c, e2, v2, m2⟩ := wordStoreRow entry b 20 5 8 r2 bPC (by decide) (start.place.output + 8#64)
    (by rw [preserved 20 (by decide), output]; rfl) ownOutput (outputWord 8 (by decide))
    (aligned 8 (by decide) (by decide))
  have cPC : c.cpu.pc = start.place.code + 438#64 := advancedPC (offset := 434) (width := 4) bPC (by rw [v2]; rfl)
  obtain ⟨d, e3, v3, m3⟩ := wordStoreRow entry c 20 19 16 r3 cPC (by decide) (start.place.output + 16#64)
    (by rw [v2, registerAdvance, preserved 20 (by decide), output]; rfl) ownOutput (outputWord 16 (by decide))
    (aligned 16 (by decide) (by decide))
  refine ⟨d, Path.step e0 (Path.step e1 (Path.step e2 (Path.step e3 (.done _)))),
    advancedPC (offset := 438) (width := 4) cPC (by rw [v3]; rfl), ?_, ?_⟩
  · intro r diff
    rw [v3, registerAdvance, v2, registerAdvance, preserved r diff]
  · rw [m3, m2, m1, m0, v2, registerAdvance, constant, preserved 19 (by decide)]
    rfl

end Snappy.FrameUncompress.RISCV64

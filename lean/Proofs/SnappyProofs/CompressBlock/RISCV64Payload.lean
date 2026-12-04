import SnappyProofs.CompressBlock.RISCV64CopyBytes

noncomputable section

namespace Snappy.CompressBlock.RISCV64

open LeanRV64D LeanRV64D.Functions SnappyProofs.RISCV64Scalar
open Snappy.ReadLength.RISCV64 (Event containsOffset)
open Snappy.Compress.RISCV64.Encoder
open Snappy.UncompressBlock.RISCV64 (OwnsEvents)

set_option maxRecDepth 65536
set_option maxHeartbeats 12000000

def copyPreserved (reg : Reg) : Prop := reg ≠ 5 ∧ reg ≠ 6 ∧ reg ≠ 7 ∧ reg ≠ 21

theorem copyByte_pc (s : CPU) (value : BitVec 8) : (copyByteCPU s value).pc = s.pc := rfl

private theorem copyByte_reg5 (s : CPU) (value : BitVec 8) :
    (copyByteCPU s value).reg 5 = s.reg 5 - 1#64 := by
  rw [← BitVec.add_neg_eq_sub]
  simp [copyByteCPU, reg_put]

private theorem copyByte_reg6 (s : CPU) (value : BitVec 8) :
    (copyByteCPU s value).reg 6 = s.reg 6 + 1#64 := by simp [copyByteCPU, reg_put]

private theorem copyByte_reg21 (s : CPU) (value : BitVec 8) :
    (copyByteCPU s value).reg 21 = s.reg 21 + 1#64 := by simp [copyByteCPU, reg_put]

private theorem copyByte_other (s : CPU) (value : BitVec 8) (r : Reg) (keeps : copyPreserved r) :
    (copyByteCPU s value).reg r = s.reg r := by
  obtain ⟨at5, at6, at7, at21⟩ := keeps
  by_cases zero : r = (0 : Reg)
  · subst r
    rw [reg_zero, reg_zero]
  · simp only [copyByteCPU, reg_put, ite_eq_right zero, ite_eq_right at5, ite_eq_right at6,
      ite_eq_right at7, ite_eq_right at21]

private theorem offsetBump (base : Addr) (i : Nat) :
    base + BitVec.ofNat 64 i + 1#64 = base + BitVec.ofNat 64 (i + 1) := by
  change base + BitVec.ofNat 64 i + BitVec.ofNat 64 1 = _
  rw [BitVec.add_assoc, BitVec.ofNat_add]

private theorem write8_same (m : Memory) (base : Addr) (byte : BitVec 8) :
    (m.write8 base byte).read8 base = byte := by simp [Arm64.Memory.write8, Arm64.Memory.read8]

private theorem write8_elsewhere (m : Memory) (base a : Addr) (byte : BitVec 8) (apart : a ≠ base) :
    (m.write8 base byte).cells a = m.cells a := by simp [Arm64.Memory.write8, apart]

private theorem targetDistinct {start : Call} (entry : Entry image start) {i j : Nat}
    (iFit : i < start.targetRegion.size) (jFit : j < start.targetRegion.size) (different : i ≠ j) :
    start.target + BitVec.ofNat 64 i ≠ start.target + BitVec.ofNat 64 j := by
  intro equal
  have fits : start.targetRegion.valid := entry.regions _ (by simp)
  unfold Snappy.ReadLength.RISCV64.Region.valid at fits
  have index := congrArg BitVec.toNat ((BitVec.add_right_inj start.target).mp equal)
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : j < 2 ^ 64)] at index
  exact different index

def copyRangeEvents (start : Call) (loop : LiteralLoop) : Nat → Nat → Nat → List Event
  | 0, _, _ => [copyExitEvent start.code loop]
  | n + 1, source, dest =>
    copyByteTrace start.code loop (start.source + BitVec.ofNat 64 source) (start.target + BitVec.ofNat 64 dest) ++
      copyRangeEvents start loop n (source + 1) (dest + 1)

theorem ownsCopyRange {start : Call} (entry : Entry image start) (loop : LiteralLoop)
    (count source dest : Nat) (fits : source + count ≤ start.input.length) (past : List Event) :
    OwnsEvents (fun a => Borrowed start a 1) past (copyRangeEvents start loop count source dest) := by
  induction count generalizing source dest past with
  | zero =>
    exact ownsInstructions start.code [(loop.offset, 4)] _ past
  | succ count ih =>
    have within : start.inputRegion.contains (start.source + BitVec.ofNat 64 source) 1 :=
      containsOffset (entry.regions start.inputRegion (by simp))
        (by change source + 1 ≤ start.input.length; omega) (by decide)
    apply OwnsEvents.append (ownsByteCopy start loop _ _ (.inr (.inl within)) past)
    exact ih (source + 1) (dest + 1) (by omega) _

structure Copied (start : Call) (before after : Cursor start) (loop : LiteralLoop)
    (source dest count : Nat) (trace : List Event) : Prop where
  retired : Path image start.code trace before.machine after.machine
  budget : trace.length = 7 * count + 1
  pc : after.cpu.pc = start.code + BitVec.ofNat 64 (loop.offset + 20)
  remaining : after.cpu.reg 5 = 0#64
  sourceEnd : after.cpu.reg 6 = start.source + BitVec.ofNat 64 (source + count)
  outputEnd : after.cpu.reg 21 = start.target + BitVec.ofNat 64 (dest + count)
  preserved : ∀ r, copyPreserved r → after.cpu.reg r = before.cpu.reg r
  payload : ∀ i < count, after.memory.read8 (start.target + BitVec.ofNat 64 (dest + i)) =
    start.memory.read8 (start.source + BitVec.ofNat 64 (source + i))
  outside : ∀ address, (∀ i < count, address ≠ start.target + BitVec.ofNat 64 (dest + i)) →
    after.memory.cells address = before.memory.cells address
  exactTrace : trace = copyRangeEvents start loop count source dest

/-- The loop copies exactly the selected source interval and leaves all
cells outside its written output interval unchanged. -/
theorem copyRange {start : Call} (entry : Entry image start) (loop : LiteralLoop)
    (count source dest : Nat) (c : Cursor start)
    (pc : c.cpu.pc = start.code + BitVec.ofNat 64 loop.offset)
    (remaining : c.cpu.reg 5 = BitVec.ofNat 64 count)
    (input : c.cpu.reg 6 = start.source + BitVec.ofNat 64 source)
    (output : c.cpu.reg 21 = start.target + BitVec.ofNat 64 dest)
    (sourceFits : source + count ≤ start.input.length)
    (outputFits : dest + count ≤ start.targetRegion.size) :
    ∃ after : Cursor start, ∃ trace, Copied start c after loop source dest count trace := by
  induction count generalizing source dest c with
  | zero =>
    obtain ⟨after, ran, cpu, memory⟩ := copyExitTrace entry c loop pc remaining
    refine ⟨after, _, .next ran (.done _), rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl⟩
    · rw [cpu]
    · rw [cpu]; exact remaining
    · rw [cpu, Nat.add_zero]; exact input
    · rw [cpu, Nat.add_zero]; exact output
    · intro r _; rw [cpu]; rfl
    · intro i smaller; omega
    · intro a _; rw [memory]
  | succ n ih =>
    have nFits : n + 1 < 2 ^ 64 := by have h := entry.count; omega
    have nonzero : c.cpu.reg 5 ≠ 0#64 := by
      intro hz
      have equal := congrArg BitVec.toNat (remaining.symm.trans hz)
      have reduced : (n + 1) % 2 ^ 64 = 0 := equal
      rw [Nat.mod_eq_of_lt nFits] at reduced
      omega
    have sourceOwned : start.inputRegion.contains (start.source + BitVec.ofNat 64 source) 1 :=
      containsOffset (entry.regions start.inputRegion (by simp)) (by change source + 1 ≤ start.input.length; omega) (by decide)
    have destOwned : start.targetRegion.contains (start.target + BitVec.ofNat 64 dest) 1 :=
      containsOffset (entry.regions start.targetRegion (by simp)) (by omega) (by decide)
    have readable : Readable start (c.cpu.reg 6) 1 := by rw [input]; exact .inl (.inr (.inl sourceOwned))
    have writable : Writable start (c.cpu.reg 21) 1 := by rw [output]; exact .inr (.inr (.inl destOwned))
    obtain ⟨mid, ran, cpu, memory⟩ := copyByteExact entry c loop pc nonzero readable writable
    rw [input, output] at ran
    let first := copyByteTrace start.code loop (start.source + BitVec.ofNat 64 source)
      (start.target + BitVec.ofNat 64 dest)
    have cost : first.length = 7 := rfl
    have samePC : mid.cpu.pc = start.code + BitVec.ofNat 64 loop.offset := by
      rw [cpu, copyByte_pc, pc]
    have nextCount : mid.cpu.reg 5 = BitVec.ofNat 64 n := by
      rw [cpu, copyByte_reg5, remaining, BitVec.ofNat_add]
      change BitVec.ofNat 64 n + 1#64 - 1#64 = _
      bv_omega
    have nextInput : mid.cpu.reg 6 = start.source + BitVec.ofNat 64 (source + 1) := by
      rw [cpu, copyByte_reg6, input, offsetBump]
    have nextOutput : mid.cpu.reg 21 = start.target + BitVec.ofNat 64 (dest + 1) := by
      rw [cpu, copyByte_reg21, output, offsetBump]
    obtain ⟨after, rest, result⟩ := ih (source + 1) (dest + 1) mid samePC nextCount nextInput nextOutput
      (by omega) (by omega)
    refine ⟨after, first ++ rest, Path.append ran result.retired, ?_, result.pc, result.remaining, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [List.length_append, cost, result.budget]
      omega
    · rw [result.sourceEnd, show source + 1 + n = source + (n + 1) by omega]
    · rw [result.outputEnd, show dest + 1 + n = dest + (n + 1) by omega]
    · intro r stays
      rw [result.preserved r stays, cpu, copyByte_other _ _ _ stays]
    · intro i hi
      cases i with
      | zero =>
        rw [Nat.add_zero, Nat.add_zero]
        have untouched := result.outside (start.target + BitVec.ofNat 64 dest) (fun k small =>
          targetDistinct entry (by omega) (by omega) (by omega))
        unfold Arm64.Memory.read8
        rw [untouched]
        change mid.memory.read8 (start.target + BitVec.ofNat 64 dest) = _
        rw [memory, output, write8_same, input]
        unfold Arm64.Memory.read8
        rw [c.readonlyCell entry (region := start.inputRegion) (by simp) sourceOwned]
      | succ i =>
        have narrow : i < n := by omega
        have read := result.payload i narrow
        rwa [show dest + 1 + i = dest + (i + 1) by omega, show source + 1 + i = source + (i + 1) by omega] at read
    · intro a apart
      have tail := result.outside a (fun i small => by
        rw [show dest + 1 + i = dest + (i + 1) by omega]
        exact apart (i + 1) (by omega))
      rw [tail, memory, output]
      apply write8_elsewhere
      exact apart 0 (by omega)

    · rw [result.exactTrace]
      rfl

end Snappy.CompressBlock.RISCV64

import SnappyProofs.FrameUncompress.RISCV64IdentifierGate

noncomputable section

namespace Snappy.FrameUncompress.RISCV64

open LeanRV64D LeanRV64D.Functions SnappyProofs.RISCV64Scalar
open Snappy.ReadLength.RISCV64 (Event site containsOffset)

def identifierByte (i : Nat) : UInt8 := ([115, 78, 97, 80, 112, 89] : List UInt8)[i]!

def identifierOffset (i : Nat) : Nat := 350 + 12 * i

def identifierDisplacement (i : Nat) : BitVec 13 := BitVec.ofNat 13 (96 - 12 * i)

private theorem identifierRows (i : Fin 6) :
    AtRow (identifierOffset i.val) 4 (.LOAD (BitVec.ofNat 12 i.val, .Regidx 7, .Regidx 5, true, 1)) ∧
    AtRow (identifierOffset i.val + 4) 4
      (.ITYPE (BitVec.ofNat 12 (identifierByte i.val).toNat, .Regidx 0, .Regidx 6, .ADDI)) ∧
    AtRow (identifierOffset i.val + 8) 4 (.BTYPE (identifierDisplacement i.val, .Regidx 6, .Regidx 5, .BNE)) ∧
    (BitVec.ofNat 64 (identifierOffset i.val + 8) + (identifierDisplacement i.val).signExtend 64 = 454#64) ∧
    ((BitVec.ofNat 12 i.val).signExtend 64 = BitVec.ofNat 64 i.val) ∧
    ((BitVec.ofNat 12 (identifierByte i.val).toNat).signExtend 64 = laneWord (identifierByte i.val)) := by
  have bound := i.isLt
  have cases : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 ∨ i.val = 4 ∨ i.val = 5 := by omega
  rcases cases with k | k | k | k | k | k <;> rw [k] <;>
    exact ⟨⟨rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩

def identifierEvents (p : Placement) (payload i : Nat) : List Event :=
  [site p.code (identifierOffset i) 4 [⟨.read, p.data + BitVec.ofNat 64 (payload + i), 1⟩],
   site p.code (identifierOffset i + 4) 4, site p.code (identifierOffset i + 8) 4]

private theorem keptPut (c : CPU) (width : Nat) (r changed : Reg) (value : Addr) (apart : r ≠ changed) :
    ((c.put changed value).advance width).reg r = c.reg r := by
  change (c.put changed value).reg r = _
  rw [reg_put, ite_eq_right apart]
  split
  · rename_i h
    subst r
    exact (reg_zero c).symm
  · rfl

set_option maxRecDepth 4096 in
theorem compareIdentifierByte {start : Invocation} (entry : Entry start) (before : Cursor start) (i : Fin 6)
    (payload : Nat) (valid : payload + i.val < start.place.bytes.size)
    (pc : before.cpu.pc = start.place.code + BitVec.ofNat 64 (identifierOffset i.val))
    (pointer : before.cpu.reg 7 = start.place.data + BitVec.ofNat 64 payload) :
    ∃ after : Cursor start, Path start.place.code (identifierEvents start.place payload i.val) before.machine after.machine ∧
      after.cpu.pc = start.place.code + BitVec.ofNat 64
        (if start.place.bytes[payload + i.val]'valid = identifierByte i.val then identifierOffset (i.val + 1) else 454) ∧
      (∀ r : Reg, r ≠ 5 → r ≠ 6 → after.cpu.reg r = before.cpu.reg r) ∧
      after.memory = before.memory := by
  obtain ⟨r0, r1, r2, lands, imm, expected⟩ := identifierRows i
  have borrowed : start.place.encoded ∈ start.place.borrowed := by simp [Placement.borrowed]
  have mapped := entry.mapped _ (List.mem_append_left _ (List.mem_append_right _ borrowed))
  let address := start.place.data + BitVec.ofNat 64 (payload + i.val)
  have owns : Within (start.place.borrowed ++ start.place.mutable) address 1 :=
    ⟨_, List.mem_append_left _ borrowed, containsOffset mapped (by change _ ≤ start.place.bytes.size; omega) (by decide)⟩
  have loc : before.cpu.reg 7 + (BitVec.ofNat 12 i.val).signExtend 64 = address := by
    dsimp only [address]
    rw [pointer, imm, BitVec.add_assoc, BitVec.ofNat_add]
  obtain ⟨a, e0, v0, m0⟩ := byteRow entry before 7 5 _ r0 pc address loc owns
  rw [show address = start.place.data + BitVec.ofNat 64 (payload + i.val) from rfl,
    sourceByte entry before _ valid] at v0
  have apc : a.cpu.pc = start.place.code + BitVec.ofNat 64 (identifierOffset i.val + 4) :=
    advancedPC (offset := identifierOffset i.val) (width := 4) pc (by rw [v0]; rfl)
  obtain ⟨b, e1, v1, m1⟩ := addImmediateRow entry a 6 0 _ r1 apc
  have bpc : b.cpu.pc = start.place.code + BitVec.ofNat 64 (identifierOffset i.val + 8) :=
    advancedPC (offset := identifierOffset i.val + 4) (width := 4) apc (by rw [v1]; rfl)
  have observed : b.cpu.reg 5 = laneWord (start.place.bytes[payload + i.val]'valid) := by
    rw [v1, keptPut _ _ _ _ _ (by decide)]
    rw [v0]
    rfl
  have target : b.cpu.reg 6 = laneWord (identifierByte i.val) := by
    rw [v1, reg_zero, show (0 : Addr) = 0#64 from rfl, BitVec.zero_add, expected]
    rfl
  have test : branchTaken .BNE (b.cpu.reg 5) (b.cpu.reg 6) =
      decide (start.place.bytes[payload + i.val]'valid ≠ identifierByte i.val) := by
    change (!(b.cpu.reg 5 == b.cpu.reg 6)) = _
    rw [observed, target]
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.not_eq_true', beq_eq_false_iff_ne, decide_eq_true_eq]
    constructor
    · intro ne eq
      exact ne (congrArg laneWord eq)
    · intro ne eq
      have h := congrArg BitVec.toNat eq
      rw [laneWordNat, laneWordNat] at h
      exact ne (UInt8.toNat_inj.mp h)
  obtain ⟨c, e2, v2, m2⟩ := branchRow entry b 5 6 _ .BNE r2 bpc (target := 454) lands (by decide)
  refine ⟨c, Path.step e0 (Path.step e1 (Path.step e2 (.done _))), ?_, ?_, m2.trans (m1.trans m0)⟩
  · rw [v2, test]
    have next : identifierOffset i.val + 8 + 4 = identifierOffset (i.val + 1) := by
      simp only [identifierOffset]
      omega
    by_cases h : start.place.bytes[payload + i.val]'valid = identifierByte i.val <;> simp_all
  · intro r h5 h6
    rw [v2]
    change b.cpu.reg r = before.cpu.reg r
    rw [v1, keptPut _ _ _ _ _ h6, v0, keptPut _ _ _ _ _ h5]

end Snappy.FrameUncompress.RISCV64

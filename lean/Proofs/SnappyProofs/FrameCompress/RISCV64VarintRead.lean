import SnappyProofs.FrameCompress.RISCV64VarintFrame

noncomputable section

namespace Snappy.FrameCompress.RISCV64
open LeanRV64D SnappyProofs.RISCV64Scalar
open Snappy.Compress.RISCV64

theorem readByteWrite (memory : Memory) (destination address : Addr) (value : BitVec 8) :
    (memory.write8 destination value).read8 address =
      if address = destination then value else memory.read8 address := by
  by_cases same : address = destination <;> simp [Arm64.Memory.read8, Arm64.Memory.write8, same]

theorem writeVarintRead (bytes : List UInt8) (m : Memory) (base : Addr) (i : Nat) (b : UInt8)
    (picked : bytes[i]? = some b) (limit : bytes.length ≤ 5) :
    (writeVarint m base bytes).read8 (base + BitVec.ofNat 64 i) = b.toBitVec := by
  induction bytes generalizing m base i with
  | nil => simp at picked
  | cons byte rest ih =>
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at picked
      subst b
      unfold writeVarint Arm64.Memory.read8
      rw [show base + BitVec.ofNat 64 0 = base from BitVec.add_zero _]
      have apart (i : Nat) (small : i < rest.length) : base ≠ base + 1#64 + BitVec.ofNat 64 i := by
        rw [BitVec.add_assoc]
        intro different
        have equal := (BitVec.add_right_inj base).mp ((BitVec.add_zero base).trans different)
        change (0#64 : Addr) = BitVec.ofNat 64 1 + BitVec.ofNat 64 i at equal
        rw [← BitVec.ofNat_add] at equal
        have nat := congrArg BitVec.toNat equal
        simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by simp at limit; omega : 1 + i < 2 ^ 64)] at nat
        omega
      have cell : (writeVarint (m.write8 base byte.toBitVec) (base + 1#64) rest).cells base =
          (m.write8 base byte.toBitVec).cells base := varintWrite_frame _ _ _ _ apart
      change (match (writeVarint (m.write8 base byte.toBitVec) (base + 1#64) rest).cells base with
        | some (_, value) => value | none => 0#8) = _
      rw [cell]
      change (m.write8 base byte.toBitVec).read8 base = _
      simp [readByteWrite]
    | succ i =>
      change (writeVarint (m.write8 base byte.toBitVec) (base + 1#64) rest).read8
        (base + BitVec.ofNat 64 (i + 1)) = _
      rw [BitVec.ofNat_add, BitVec.add_comm (BitVec.ofNat 64 i), ← BitVec.add_assoc]
      exact ih _ _ _ picked (by simp at limit; omega)

end Snappy.FrameCompress.RISCV64

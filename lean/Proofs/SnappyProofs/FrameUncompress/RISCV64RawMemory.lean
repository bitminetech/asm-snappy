import SnappyProofs.FrameUncompress.RISCV64RawCopy
import SnappyProofs.FrameUncompress.RISCV64Scope

noncomputable section

namespace Snappy.FrameUncompress.RISCV64

open SnappyProofs.RISCV64Scalar
open Snappy.ReadLength.RISCV64 (Region)

private theorem copyLast (p : Placement) (m : Memory) (source dest length : Nat) :
    rawCopyMemory p m source dest (length + 1) =
      (rawCopyMemory p m source dest length).write8 (copyAddress p.output (dest + length))
        (m.read8 (copyAddress p.data (source + length))) := by
  unfold rawCopyMemory
  rw [List.range_succ, List.foldl_append]
  rfl

private theorem copyAddressesApart (base : Addr) {a b : Nat}
    (ha : a < 2^64) (hb : b < 2^64) (apart : a ≠ b) :
    copyAddress base a ≠ copyAddress base b := by
  intro same
  have words := congrArg BitVec.toNat ((BitVec.add_right_inj base).mp same)
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at words
  exact apart words

theorem rawCopyCellsOutside {p : Placement} (m : Memory) (source dest length : Nat) (a : Addr)
    (other : ∀ i < length, a ≠ copyAddress p.output (dest + i)) :
    (rawCopyMemory p m source dest length).cells a = m.cells a := by
  induction length with
  | zero => rfl
  | succ length ih =>
    rw [copyLast]
    have different := other length (by omega)
    simp only [Arm64.Memory.write8, different, ite_false]
    exact ih (fun i low => other i (by omega))

theorem rawCopyRead {p : Placement} (m : Memory) (source dest length i : Nat)
    (bounded : dest + length < 2^64) (inside : i < length) :
    (rawCopyMemory p m source dest length).read8 (copyAddress p.output (dest + i)) =
      m.read8 (copyAddress p.data (source + i)) := by
  induction length with
  | zero => omega
  | succ length ih =>
    rw [copyLast]
    by_cases last : i = length
    · subst i
      unfold Arm64.Memory.read8 Arm64.Memory.write8
      simp
    · have apart := copyAddressesApart p.output (a := dest + i) (b := dest + length) (by omega) (by omega) (by omega)
      unfold Arm64.Memory.read8
      simp only [Arm64.Memory.write8, apart, ite_false]
      exact ih (by omega) (by omega)

theorem rawCopyPreservesFrame {start : Invocation} (entry : Entry start) (m : Memory)
    (source dest len : Nat) (room : dest + len ≤ start.place.outputBytes.size) {address : Addr}
    (inside : start.place.frame.contains address 1) :
    (rawCopyMemory start.place m source dest len).cells address = m.cells address := by
  have separation := entry.mutableSeparate
  unfold Placement.mutable at separation
  have apart := (List.pairwise_cons.mp separation).1 start.place.outputBytes (by simp)
  apply rawCopyCellsOutside
  intro j small eq
  have point := outputContained entry (offset := dest + j) (length := 1) (by omega)
  exact Snappy.ReadLength.RISCV64.separatedPoint apart inside (eq.symm ▸ point)

end Snappy.FrameUncompress.RISCV64

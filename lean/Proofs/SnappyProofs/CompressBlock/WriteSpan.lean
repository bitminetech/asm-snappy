import SnappyProofs.CompressBlock.ARM64SmallEncoding

namespace Snappy.CompressBlock.ARM64
open Arm64

/-- An output write fills exactly the given consecutive bytes and
leaves all other raw memory cells intact. -/
structure WriteSpan (before after : Memory) (dest : Addr) (bytes : List UInt8) : Prop where
  contents : spanBytes after dest bytes.length = bytes
  outside : ∀ a, (∀ i < bytes.length, a ≠ dest + BitVec.ofNat 64 i) → after.cells a = before.cells a

theorem WriteSpan.nil (memory : Memory) (destination : Addr) :
    WriteSpan memory memory destination [] :=
  ⟨rfl, fun _ _ => rfl⟩


theorem spanBytes_append (m : Memory) (a : Addr) (n k : Nat) :
    spanBytes m a (n + k) = spanBytes m a n ++ spanBytes m (a + BitVec.ofNat 64 n) k := by
  have count (x : Addr) (j : Nat) : (spanBytes m x j).length = j := by simp [spanBytes]
  apply List.ext_getElem (by simp [count])
  intro i hi bound
  by_cases left : i < n
  · have hn : i < (spanBytes m a n).length := by rw [count]; exact left
    rw [List.getElem_append_left hn]
    simp [spanBytes]
  · have hn : (spanBytes m a n).length ≤ i := by rw [count]; omega
    rw [List.getElem_append_right hn]
    simp only [spanBytes, List.getElem_ofFn, List.length_ofFn]
    have addr : a + BitVec.ofNat 64 n + BitVec.ofNat 64 (i - n) = a + BitVec.ofNat 64 i := by
      rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat, Nat.add_sub_cancel' (by omega : n ≤ i)]
    rw [addr]

theorem spanBytes_eq_of_cells {m n : Memory} {base : Addr} {count : Nat}
    (equal : ∀ i < count, m.cells (base + BitVec.ofNat 64 i) = n.cells (base + BitVec.ofNat 64 i)) :
    spanBytes m base count = spanBytes n base count := by
  unfold spanBytes
  apply congrArg List.ofFn
  funext i
  unfold Memory.read8
  rw [equal i.val i.isLt]

theorem WriteSpan.prefix_stays {n t : Memory} {base : Addr} {size : Nat} {bytes : List UInt8}
    (tail : WriteSpan n t (base + BitVec.ofNat 64 size) bytes)
    (fits : size + bytes.length ≤ 2 ^ 64) :
    spanBytes t base size = spanBytes n base size := by
  apply spanBytes_eq_of_cells
  intro i inHead
  apply tail.outside
  intro j inTail conflict
  rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat] at conflict
  have values := congrArg BitVec.toNat ((BitVec.add_right_inj base).mp conflict)
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : size + j < 2 ^ 64)] at values
  omega

theorem WriteSpan.extend {n t : Memory} {base : Addr} {prefixBytes bytes : List UInt8}
    (prior : spanBytes n base prefixBytes.length = prefixBytes)
    (tail : WriteSpan n t (base + BitVec.ofNat 64 prefixBytes.length) bytes)
    (fits : prefixBytes.length + bytes.length ≤ 2 ^ 64) :
    spanBytes t base (prefixBytes ++ bytes).length = prefixBytes ++ bytes := by
  rw [List.length_append, spanBytes_append, tail.prefix_stays fits, prior, tail.contents]

/-- Consecutive byte runs compose without changing the earlier bytes
when their combined length fits the address width. -/
theorem WriteSpan.append {m n t : Memory} {base : Addr} {a b : List UInt8}
    (head : WriteSpan m n base a) (tail : WriteSpan n t (base + BitVec.ofNat 64 a.length) b)
    (fits : a.length + b.length ≤ 2 ^ 64) : WriteSpan m t base (a ++ b) := by
  refine ⟨tail.extend head.contents fits, ?_⟩
  intro loc outside
  have headAway : ∀ i < a.length, loc ≠ base + BitVec.ofNat 64 i :=
    fun i hi => outside i (by rw [List.length_append]; omega)
  have tailAway : ∀ i < b.length, loc ≠ base + BitVec.ofNat 64 a.length + BitVec.ofNat 64 i := by
    intro i hi
    rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat]
    exact outside (a.length + i) (by rw [List.length_append]; omega)
  exact (tail.outside loc tailAway).trans (head.outside loc headAway)

theorem writeSpan_byte (m : Memory) (a : Addr) (b : BitVec 8) :
    WriteSpan m (m.write8 a b) a [UInt8.ofBitVec b] := by
  refine ⟨?_, ?_⟩
  · unfold spanBytes
    rw [List.ofFn_succ]
    change UInt8.ofBitVec ((m.write8 a b).read8 (a + 0#64)) :: [] = _
    simp [BitVec.add_zero, Memory.read8, Memory.write8]
  · intro loc outside
    have apart : loc ≠ a := by
      have h := outside 0 (by simp)
      rw [show BitVec.ofNat 64 0 = 0#64 by rfl, BitVec.add_zero] at h
      exact h
    simp [Memory.write8, apart]

theorem writeSpan_half (m : Memory) (a : Addr) (b : BitVec 16) :
    WriteSpan m (m.write16 a b) a
      [UInt8.ofBitVec (b.extractLsb' 0 8), UInt8.ofBitVec (b.extractLsb' 8 8)] := by
  unfold Memory.write16
  rw [BitVec.add_zero]
  have first := writeSpan_byte m a (b.extractLsb' 0 8)
  have second := writeSpan_byte (m.write8 a (b.extractLsb' 0 8)) (a + 1#64) (b.extractLsb' 8 8)
  exact first.append second (by simp)

end Snappy.CompressBlock.ARM64

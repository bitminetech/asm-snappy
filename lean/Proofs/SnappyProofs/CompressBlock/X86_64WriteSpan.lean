import SnappyProofs.CompressBlock.X86_64Payload

namespace Snappy.CompressBlock.X86_64

open X86

def spanBytes (memory : Mem) (address : Val) (count : Nat) : List UInt8 :=
  List.ofFn (fun index : Fin count => UInt8.ofBitVec (memory.read (address + BitVec.ofNat 64 index.val)))

/-- A proved write specifies the complete byte sequence and preserves
every addressed cell outside that sequence. -/
structure WriteSpan (before after : Mem) (dest : Val) (bytes : List UInt8) : Prop where
  contents : spanBytes after dest bytes.length = bytes
  outside : ∀ a, ¬ContainsByte dest bytes.length a → after.read a = before.read a

theorem WriteSpan.nil (memory : Mem) (destination : Val) :
    WriteSpan memory memory destination [] :=
  ⟨rfl, fun _ _ => rfl⟩

theorem spanBytes_append (m : Mem) (a : Val) (n k : Nat) :
    spanBytes m a (n + k) = spanBytes m a n ++ spanBytes m (a + BitVec.ofNat 64 n) k := by
  have count (x : Val) (j : Nat) : (spanBytes m x j).length = j := by simp [spanBytes]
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

theorem spanBytes_eq_of_reads {m n : Mem} {base : Val} {count : Nat}
    (equal : ∀ i < count, m.read (base + BitVec.ofNat 64 i) = n.read (base + BitVec.ofNat 64 i)) :
    spanBytes m base count = spanBytes n base count := by
  unfold spanBytes
  apply congrArg List.ofFn
  funext i
  rw [equal i.val i.isLt]

theorem WriteSpan.prefix_stays {n t : Mem} {base : Val} {size : Nat} {bytes : List UInt8}
    (tail : WriteSpan n t (base + BitVec.ofNat 64 size) bytes)
    (fits : size + bytes.length ≤ 2 ^ 64) : spanBytes t base size = spanBytes n base size := by
  apply spanBytes_eq_of_reads
  intro i inHead
  apply tail.outside
  rintro ⟨j, inTail, conflict⟩
  rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat] at conflict
  have values := congrArg BitVec.toNat ((BitVec.add_right_inj base).mp conflict)
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : size + j < 2 ^ 64)] at values
  omega

theorem WriteSpan.extend {n t : Mem} {base : Val} {prior bytes : List UInt8}
    (head : spanBytes n base prior.length = prior)
    (tail : WriteSpan n t (base + BitVec.ofNat 64 prior.length) bytes)
    (fits : prior.length + bytes.length ≤ 2 ^ 64) :
    spanBytes t base (prior ++ bytes).length = prior ++ bytes := by
  rw [List.length_append, spanBytes_append, tail.prefix_stays fits, head, tail.contents]

/-- Compose writes to adjacent spans while preserving all earlier bytes. -/
theorem WriteSpan.append {m n t : Mem} {base : Val} {a b : List UInt8}
    (head : WriteSpan m n base a) (tail : WriteSpan n t (base + BitVec.ofNat 64 a.length) b)
    (fits : a.length + b.length ≤ 2 ^ 64) : WriteSpan m t base (a ++ b) := by
  refine ⟨tail.extend head.contents fits, ?_⟩
  intro loc outside
  have headAway : ¬ContainsByte base a.length loc := by
    rintro ⟨i, hi, eq⟩
    exact outside ⟨i, by rw [List.length_append]; omega, eq⟩
  have tailAway : ¬ContainsByte (base + BitVec.ofNat 64 a.length) b.length loc := by
    rintro ⟨i, hi, eq⟩
    rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat] at eq
    exact outside ⟨a.length + i, by rw [List.length_append]; omega, eq⟩
  exact (tail.outside loc tailAway).trans (head.outside loc headAway)

theorem WriteSpan.byte (m : Mem) (a : Val) (b : BitVec 8) :
    WriteSpan m (m.write a b) a [UInt8.ofBitVec b] := by
  refine ⟨?_, ?_⟩
  · unfold spanBytes
    rw [List.ofFn_succ]
    change UInt8.ofBitVec ((m.write a b).read (a + 0#64)) :: [] = _
    simp
  · intro loc outside
    exact Mem.read_write_ne _ _ _ _ (fun eq => outside ⟨0, by simp, by simpa using eq⟩)

theorem CopyEffect.writeSpan {m n : Mem} {src dest : Val} {count : Nat}
    (payload : CopyEffect m n src dest count) :
    WriteSpan m n dest (spanBytes m src count) := by
  have size : (spanBytes m src count).length = count := by simp [spanBytes]
  refine ⟨?_, ?_⟩
  · rw [size]
    unfold spanBytes
    apply congrArg List.ofFn
    funext i
    rw [payload.payload i.val i.isLt]
  · simpa only [size] using payload.frame

end Snappy.CompressBlock.X86_64

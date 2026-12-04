import SnappyProofs.CompressBlock.Certificate
import SnappyProofs.CompressBlock.X86_64FinalLiteral
import SnappyProofs.CompressBlock.X86_64CopySeries

namespace Snappy.CompressBlock.X86_64

open X86 EthLib.Networking.Snappy EthLib.Networking.Proofs.Snappy.Encode

def inputView (m : Mem) (source : Val) (length : Nat) : ByteArray :=
  (spanBytes m source length).toByteArray

theorem inputView_list (m : Mem) (source : Val) (length : Nat) :
    (inputView m source length).toList = spanBytes m source length := by
  rw [EthLib.Base.toList_eq_data_toList]
  simp [inputView]

theorem inputView_size (m : Mem) (source : Val) (length : Nat) :
    (inputView m source length).size = length := by
  have size := congrArg List.length (inputView_list m source length)
  rw [EthLib.Base.toList_eq_data_toList, Array.length_toList, ByteArray.size_data] at size
  simpa [spanBytes] using size

theorem spanBytes_slice {m : Mem} {src : Val} {length start count : Nat} (inside : start + count ≤ length) :
    spanBytes m (src + BitVec.ofNat 64 start) count = ((spanBytes m src length).drop start).take count := by
  have sizes (address : Val) (n : Nat) : (spanBytes m address n).length = n := by simp [spanBytes]
  apply List.ext_getElem
  · rw [sizes, List.length_take, List.length_drop, sizes]
    omega
  · intro i hi bounded
    rw [List.getElem_take, List.getElem_drop]
    simp only [spanBytes, List.getElem_ofFn]
    rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat]

theorem spanBytes_at {m : Mem} {source : Val} {length i : Nat} (within : i < (spanBytes m source length).length) :
    (spanBytes m source length)[i] = UInt8.ofBitVec (m.read (source + BitVec.ofNat 64 i)) := by
  simp [spanBytes]

private theorem literal_slice_size (m : Mem) (source : Val) {length lo hi : Nat} (inside : hi ≤ length) :
    literal (((spanBytes m source length).drop lo).take (hi - lo)) =
      literalHeader (hi - lo) ++ ((spanBytes m source length).drop lo).take (hi - lo) := by
  have len : (((spanBytes m source length).drop lo).take (hi - lo)).length = hi - lo := by
    simp only [List.length_take, List.length_drop, spanBytes, List.length_ofFn]
    omega
  rw [literal, len]

theorem literal_ref {m : Mem} {source : Val} {length lo hi : Nat} (ordered : lo < hi) (inside : hi ≤ length) :
    (emitLiteral ByteArray.empty (inputView m source length) lo hi).toList =
      literalHeader (hi - lo) ++ spanBytes m (source + BitVec.ofNat 64 lo) (hi - lo) := by
  have fits : hi ≤ (inputView m source length).size := by rwa [inputView_size]
  rw [EthLib.Base.toList_eq_data_toList, toList_emitLiteral _ fits]
  simp only [ite_eq_left ordered, ByteArray.data_empty, Array.toList_empty, List.nil_append]
  rw [← EthLib.Base.toList_eq_data_toList, inputView_list, spanBytes_slice (by omega : lo + (hi - lo) ≤ length)]
  exact literal_slice_size m source inside

theorem literal_append_ref {m : Mem} {source : Val} {length lo hi : Nat} (out : ByteArray)
    (_ordered : lo ≤ hi) (inside : hi ≤ length) :
    (emitLiteral out (inputView m source length) lo hi).toList =
      out.toList ++ (if lo < hi then literalHeader (hi - lo) ++ spanBytes m (source + BitVec.ofNat 64 lo) (hi - lo) else []) := by
  have fits : hi ≤ (inputView m source length).size := by rwa [inputView_size]
  rw [EthLib.Base.toList_eq_data_toList, toList_emitLiteral _ fits]
  by_cases positive : lo < hi
  · rw [ite_eq_left positive, ite_eq_left positive, ← EthLib.Base.toList_eq_data_toList (inputView m source length),
      inputView_list, spanBytes_slice (by omega : lo + (hi - lo) ≤ length), EthLib.Base.toList_eq_data_toList out]
    rw [literal_slice_size m source inside]
  · simp only [ite_eq_right positive, List.append_nil, EthLib.Base.toList_eq_data_toList]

theorem copies_append_ref (distance size : Nat) (out : ByteArray) :
    (emitCopies distance out size).toList = out.toList ++ copyOutput distance size := by
  rw [EthLib.Base.toList_eq_data_toList, toList_emitCopies, EthLib.Base.toList_eq_data_toList out]
  rfl

theorem match_certifies {m : Mem} {source : Val} {total current prior length : Nat}
    (precedes : prior < current) (_inside : current + length ≤ total)
    (agree : ∀ i < length, m.read (source + BitVec.ofNat 64 (current + i)) =
      m.read (source + BitVec.ofNat 64 (prior + i))) :
    ∀ (j : Nat) (_ : current ≤ j) (_ : j < current + length)
      (h : j < (inputView m source total).toList.length)
      (h' : j - (current - prior) < (inputView m source total).toList.length),
      (inputView m source total).toList[j] = (inputView m source total).toList[j - (current - prior)] := by
  intro j hj within h h'
  simp only [inputView_list, spanBytes_at]
  have matched := agree (j - current) (by omega)
  rw [show current + (j - current) = j by omega,
      show prior + (j - current) = j - (current - prior) by omega] at matched
  rw [matched]

end Snappy.CompressBlock.X86_64

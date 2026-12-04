import EthLib.Networking.Proofs.Snappy.Encode
import SnappyProofs.CompressBlock.X86_64CopyFullLoop
import SnappyProofs.CompressBlock.X86_64TagEncoding

namespace Snappy.CompressBlock.X86_64

open X86 EthLib.Networking.Snappy EthLib.Networking.Proofs.Snappy.Encode

def fullCopyTags (dist : Nat) : Nat → List UInt8
  | 0 => []
  | n + 1 => copyTwo dist 64 ++ fullCopyTags dist n

theorem fullCopyTags_length (dist n : Nat) : (fullCopyTags dist n).length = 3 * n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [fullCopyTags, List.length_append, ih]
    change 3 + 3 * n = 3 * (n + 1)
    omega

theorem fullCopyMemory_span (m : Mem) (out dist : Val) (n : Nat) (fit : 3 * n ≤ 2 ^ 64) :
    WriteSpan m (fullCopyMemory m out dist n) out (fullCopyTags dist.toNat n) := by
  induction n generalizing m out with
  | zero => exact WriteSpan.nil m out
  | succ n ih =>
    rw [fullCopyMemory, fullCopyTags]
    have head := copyTwoMemory_ref m out (-2) dist 64 (by decide)
    have later := ih (copyTwoMemory m out (-2) dist) (out + 3) (by omega)
    have combined := head.append later (by
      rw [fullCopyTags_length]
      change 3 + 3 * n ≤ 2 ^ 64
      omega)
    exact combined

def copyOutput (distance length : Nat) : List UInt8 :=
  (emitCopies distance ByteArray.empty length).data.toList

def copyRemainderTags (distance length : Nat) : List UInt8 :=
  if length ≤ 64 then copyElement distance length
  else copyTwo distance 60 ++ copyElement distance (length - 60)

private theorem copyOutput_step (distance length : Nat) (positive : 0 < length) :
    let fragment := if 68 ≤ length then 64 else if 64 < length then 60 else length
    copyOutput distance length = copyElement distance fragment ++ copyOutput distance (length - fragment) := by
  unfold copyOutput
  rw [emitCopies]
  simp only [show length ≠ 0 by omega, ite_false, maxCopyLength]
  rw [toList_emitCopies]
  change (ByteArray.empty ++ ⟨(copyElement distance (if 68 ≤ length then 64
      else if 64 < length then 60 else length)).toArray⟩).data.toList ++ _ = _
  simp only [ByteArray.data_append, Array.toList_append]
  rfl

theorem copyOutput_empty (distance : Nat) : copyOutput distance 0 = [] := by
  unfold copyOutput
  rw [emitCopies]
  rfl

private theorem wide_fragment (distance : Nat) {n : Nat} (wide : 12 ≤ n) :
    copyElement distance n = copyTwo distance n := by
  unfold copyElement
  rw [ite_eq_right (fun short => by have h := short.2.1; omega)]

theorem copyOutput_remainder (distance length : Nat) (lo : 4 ≤ length) (hi : length < 68) :
    copyOutput distance length = copyRemainderTags distance length := by
  rw [copyOutput_step _ _ (by omega)]
  simp only [ite_eq_right (by omega : ¬68 ≤ length)]
  by_cases extra : 64 < length
  · rw [ite_eq_left extra, wide_fragment distance (by decide)]
    rw [copyOutput_step _ _ (by omega)]
    simp only [ite_eq_right (by omega : ¬68 ≤ length - 60), ite_eq_right (by omega : ¬64 < length - 60)]
    rw [Nat.sub_self, copyOutput_empty]
    unfold copyRemainderTags
    rw [ite_eq_right (by omega : ¬length ≤ 64), List.append_nil]
  · rw [ite_eq_right extra, Nat.sub_self, copyOutput_empty]
    unfold copyRemainderTags
    rw [ite_eq_left (by omega : length ≤ 64), List.append_nil]

/-- The staged linked copy loop follows the pinned EthLib recursive
64/60/final split on every legal match length. -/
theorem copyOutput_split (distance length : Nat) (lo : 4 ≤ length) :
    let chunks := (length - 4) / 64
    copyOutput distance length =
      fullCopyTags distance chunks ++ copyRemainderTags distance (length - 64 * chunks) := by
  dsimp only
  generalize count : (length - 4) / 64 = chunks
  induction chunks generalizing length with
  | zero =>
    have short : length < 68 := by omega
    simp [fullCopyTags, copyOutput_remainder _ _ lo short]
  | succ n ih =>
    have long : 68 ≤ length := by omega
    rw [copyOutput_step _ _ (by omega), ite_eq_left long, wide_fragment distance (by decide)]
    have remaining : ((length - 64) - 4) / 64 = n := by omega
    rw [ih (length - 64) (by omega) remaining, fullCopyTags, List.append_assoc]
    have next : length - 64 - 64 * n = length - 64 * (n + 1) := by omega
    rw [next]

end Snappy.CompressBlock.X86_64

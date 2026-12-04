import SnappyProofs.CompressBlock.RISCV64Suffix
import SnappyProofs.CompressBlock.RISCV64MatchLiteral
import SnappyProofs.CompressBlock.RISCV64PublicInputs

noncomputable section

namespace Snappy.CompressBlock.RISCV64

open SnappyProofs.RISCV64Scalar
open Snappy.Compress.RISCV64.Encoder

set_option maxRecDepth 65536
set_option maxHeartbeats 14000000

theorem copyRun_public {left right : Call} (shared : PublicEq left right)
    (loop : LiteralLoop) (count src dest : Nat) :
    copyRangeEvents left loop count src dest = copyRangeEvents right loop count src dest := by
  induction count generalizing src dest with
  | zero => simp only [copyRangeEvents, shared.code]
  | succ count ih => simp only [copyRangeEvents, copyByteTrace, shared.source, shared.target, shared.code, ih]

theorem literalRun_public {left right : Call} (shared : PublicEq left right) (loop : LiteralLoop)
    (lo hi dest : Nat) :
    literalRunTrace left loop lo hi dest = literalRunTrace right loop lo hi dest := by
  simp only [literalRunTrace, shared.code, shared.target, copyRun_public shared]

theorem matchLiteralTrace_public {left right : Call} (shared : PublicEq left right)
    (emitted : ByteArray) (pending position : Nat) :
    matchLiteralTrace left emitted pending position = matchLiteralTrace right emitted pending position := by
  simp only [matchLiteralTrace, literalRun_public shared]

theorem matchLiteralBytes_public {left right : Call} (shared : PublicEq left right)
    (emitted : ByteArray) (pending position : Nat) :
    matchLiteralBytes left emitted pending position = matchLiteralBytes right emitted pending position := by
  simp only [matchLiteralBytes, shared.input]

private theorem finalCopy_public {left right : Call} (shared : PublicEq left right) (length distance : Nat)
    (dest : Addr) : lastCopyTrace left length distance dest = lastCopyTrace right length distance dest := by
  simp only [lastCopyTrace, finalOneTrace, finalTwoTrace, copyOneStoreTrace, copyTwoTrace, shared.code]

private theorem chunk_public {left right : Call} (shared : PublicEq left right) (gate : CopyGate)
    (dest : Addr) : chunkTrace left gate dest = chunkTrace right gate dest := by
  cases gate <;> simp only [chunkTrace, copyTwoTrace, shared.code]

private theorem remainder_public {left right : Call} (shared : PublicEq left right) (length distance dest : Nat) :
    remainderTrace left length distance dest = remainderTrace right length distance dest := by
  simp only [remainderTrace, shared.code, shared.target, chunk_public shared, finalCopy_public shared]

theorem copiesTrace_public {left right : Call} (shared : PublicEq left right) (distance length dest : Nat) :
    copiesTrace left distance length dest = copiesTrace right distance length dest := by
  induction length using Nat.strongRecOn generalizing dest with
  | _ length ih =>
    conv =>
      lhs
      rw [copiesTrace]
    conv =>
      rhs
      rw [copiesTrace]
    by_cases full : 68 ≤ length
    · simp only [dite_eq_left full, shared.code, shared.target, chunk_public shared, ih (length - 64) (by omega) (dest + 3)]
    · simp only [dite_eq_right full, shared.code, remainder_public shared]

theorem suffixTrace_public {left right : Call} (shared : PublicEq left right) (pending dest : Nat) :
    suffixTrace left pending dest = suffixTrace right pending dest := by
  simp only [suffixTrace, suffixFinishTrace, publicLength shared, shared.code, literalRun_public shared]

theorem suffixEncoded_public {left right : Call} (shared : PublicEq left right)
    (emitted : ByteArray) (pending : Nat) :
    suffixEncoded left emitted pending = suffixEncoded right emitted pending := by
  simp only [suffixEncoded, shared.input]

end Snappy.CompressBlock.RISCV64

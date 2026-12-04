import SnappyProofs.CompressBlock.ARM64LiteralPayload
import SnappyProofs.CompressBlock.ARM64Permissions

namespace Snappy.CompressBlock.ARM64

open Arm64
open SnappyProofs.ARM64Memory

theorem tail_final_image {base src dst : Addr} {m : Memory} {n : Nat}
    (access : TailAccess base m src dst n) :
    HasImage base (literalTailMemory m src dst n) := by
  induction n generalizing m src dst with
  | zero => exact access
  | succ n ih => exact ih access.2.2.2

theorem payload_final_image {base src dst : Addr} {m : Memory} {n : Nat}
    (access : LiteralPayloadAccess base m src dst n) :
    HasImage base (literalPayloadMemory m src dst n) :=
  tail_final_image access.2

theorem words_canWrite (m : Memory) (src dst writeAt : Addr) (n size : Nat) :
    (literalWordsMemory m src dst n).canWrite writeAt size = m.canWrite writeAt size := by
  induction n generalizing m src dst with
  | zero => rfl
  | succ n ih =>
    rw [literalWordsMemory, ih, write64_canWrite]

theorem tail_canWrite (m : Memory) (src dst writeAt : Addr) (n size : Nat) :
    (literalTailMemory m src dst n).canWrite writeAt size = m.canWrite writeAt size := by
  induction n generalizing m src dst with
  | zero => rfl
  | succ n ih =>
    rw [literalTailMemory, ih]
    exact allPerm_eq (fun a => write8_perm m dst a _) _ _ _

theorem payload_canWrite (m : Memory) (src dst writeAt : Addr) (n size : Nat) :
    (literalPayloadMemory m src dst n).canWrite writeAt size = m.canWrite writeAt size := by
  unfold literalPayloadMemory
  rw [tail_canWrite, words_canWrite]

end Snappy.CompressBlock.ARM64

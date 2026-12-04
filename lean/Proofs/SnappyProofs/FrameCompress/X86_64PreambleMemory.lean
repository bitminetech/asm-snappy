import SnappyProofs.FrameCompress.X86_64VarintLoop
import SnappyProofs.CompressBlock.X86_64WriteSpan

namespace Snappy.FrameCompress.X86_64

open X86
open Snappy.CompressBlock.X86_64 (ContainsByte WriteSpan)

theorem storeGroups_span (m : Mem) (addr : Val) (bytes : List UInt8)
    (range : bytes.length ≤ 2 ^ 64) :
    WriteSpan m (storeGroups m addr bytes) addr bytes := by
  induction bytes generalizing m addr with
  | nil => exact WriteSpan.nil _ _
  | cons byte tail ih =>
    have rest := ih (m.write addr byte.toBitVec) (addr + 1#64) (by simp only [List.length_cons] at range; omega)
    have head : WriteSpan m (m.write addr byte.toBitVec) addr [byte] := by
      simpa using WriteSpan.byte m addr byte.toBitVec
    exact head.append rest (by simp only [List.length_cons, List.length_nil] at range ⊢; omega)

theorem VarintDone.preamble {base : Val} {before after : Cpu} {count : Nat}
    (done : VarintDone base 3 before after) (length : before.regs.rax.toNat = count)
    (maximum : count ≤ 65536) :
    WriteSpan before.mem after.mem before.regs.rdi (Snappy.FrameCompress.preamble count) := by
  rw [done.output, length]
  exact storeGroups_span _ _ (Snappy.FrameCompress.preamble count)
    (by have := Snappy.FrameCompress.preamble_size count maximum; omega)

end Snappy.FrameCompress.X86_64

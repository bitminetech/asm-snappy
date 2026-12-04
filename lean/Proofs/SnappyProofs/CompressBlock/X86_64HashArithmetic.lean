import SnappyProofs.CompressBlock.X86_64HashRetire

namespace Snappy.CompressBlock.X86_64

open X86

def hashRegisterOutput (r : Regs) : Regs :=
  r.set .rax ((hashWord (BitVec.ofNat 32 r.rax.toNat) r.rcx.toNat).zeroExtend 64)

-- Arithmetic helpers keep kernel conversion from re-evaluating the
-- multiply and its large immediate while the machine path is checked.
theorem hashProduct_registers (r : Regs) (low : BitVec 32) :
    (r.set .rax (low.zeroExtend 64)).rcx = r.rcx ∧
    (r.set .rax (low.zeroExtend 64)).rax = low.zeroExtend 64 := ⟨rfl, rfl⟩

theorem hashOutput_registers (r : Regs) (low : BitVec 32)
    (word : low = BitVec.ofNat 32 r.rax.toNat * 0x1e35a7bd#32) :
    (r.set .rax (low.zeroExtend 64)).set .rax ((low >>> r.rcx.toNat).zeroExtend 64) =
      hashRegisterOutput r := by
  have overwrites (p q : Val) : (r.set .rax p).set .rax q = r.set .rax q := rfl
  rw [overwrites, word]
  rfl

end Snappy.CompressBlock.X86_64

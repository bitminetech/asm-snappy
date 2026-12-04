import SnappyProofs.UncompressBlock.RISCV64Control

noncomputable section

namespace Snappy.UncompressBlock.RISCV64

open SnappyProofs.RISCV64Scalar
open Snappy.ReadLength.RISCV64 (Access Event instructionFetch)

def scheduled (base : Addr) (offset : Nat) (data : Event := []) : Event :=
  instructionFetch (base + BitVec.ofNat 64 offset) (exactSite offset).2.1.bytes.length ++ data

theorem scheduled_at {base : Addr} {current : CPU} {offset : Nat} {data : Event}
    (pc : current.pc = base + BitVec.ofNat 64 offset)
    (access : dataOperations current.reg (exactSite offset).2.2 = data) :
    observed current (exactSite offset) = scheduled base offset data := by
  rw [observed, pc, access]
  rfl

end Snappy.UncompressBlock.RISCV64

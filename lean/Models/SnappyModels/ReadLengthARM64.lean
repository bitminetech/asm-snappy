import Arm64.Trusted.ISA.Semantics
import SnappyModels.ReadLength

namespace Snappy.ReadLength.ARM64

open Arm64

abbrev Addr := BitVec 64

def program (base : Addr) : Program :=
  .ofWords base Image.arm64Words [] noSyscalls

/-- A loader supplies each executable word of the function at its indicated
offset. The alignment and fetch permissions are independent of operand reads. -/
def HasImage (base : Addr) (mem : Memory) : Prop :=
  ∀ i : Fin Image.arm64Words.length,
    let addr := base + BitVec.ofNat 64 (4 * i.val)
    addr.toNat % 4 = 0 ∧ mem.canExec addr 4 = true ∧ mem.read32 addr = Image.arm64Words[i]

end Snappy.ReadLength.ARM64

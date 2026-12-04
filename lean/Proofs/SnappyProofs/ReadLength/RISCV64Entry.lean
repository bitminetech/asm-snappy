import SnappyModels.ReadLength
import SnappyProofs.ReadLength.RISCV64Data
import SnappyProofs.ReadLength.RISCV64Schedule

noncomputable section

namespace Snappy.ReadLength.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 SnappyProofs.RISCV64Scalar

structure Region where
  base : Addr
  size : Nat
  deriving DecidableEq

def Region.valid (r : Region) : Prop := r.base.toNat + r.size ≤ 2 ^ 64

def Region.contains (r : Region) (a : Addr) (width : Nat) : Prop :=
  r.base.toNat ≤ a.toNat ∧ a.toNat + width ≤ r.base.toNat + r.size

def Region.disjoint (a b : Region) : Prop :=
  a.size = 0 ∨ b.size = 0 ∨
    a.base.toNat + a.size ≤ b.base.toNat ∨ b.base.toNat + b.size ≤ a.base.toNat

structure Placement where
  codeBase : Addr
  descriptor : Region
  input : Region
  output : Region
  bytes : List UInt8
  deriving DecidableEq

/-- The exact linked image is 74 bytes. A Sail Ziccif aligned 4-byte
fetch of the last 2-byte instruction may also read the two trailing bytes.
They may have arbitrary contents and must be executable ordinary RAM. -/
def Placement.executable (p : Placement) : Region := ⟨p.codeBase, 76⟩

def placedImage (p : Placement) (memory : Memory) : Prop :=
  ∀ j b, Image.riscv64Instructions.flatten[j]? = some b →
    memory.read8 (p.codeBase + BitVec.ofNat 64 j) = b.toBitVec

abbrev CallState := Placement × RegisterMachine × CPU × Memory

def CallState.call (s : CallState) : Placement := s.1

def CallState.machine (s : CallState) : RegisterMachine := s.2.1

def CallState.view (s : CallState) : CPU := s.2.2.1

def CallState.memory (s : CallState) : Memory := s.2.2.2

/-- Loader and caller supply independent extents, own the output, and
execute this local leaf in ordinary noninterfering RAM. There is a
separate permission grant for all 76 executable bytes. -/
structure Entry (s : CallState) : Prop where
  codeValid : s.call.executable.valid
  descriptorValid : s.call.descriptor.valid
  inputValid : s.call.input.valid
  outputValid : s.call.output.valid
  descriptorSize : 16 ≤ s.call.descriptor.size
  inputSize : s.call.bytes.length ≤ s.call.input.size
  outputSize : 16 ≤ s.call.output.size
  codeAlign : s.call.codeBase.toNat % 2 = 0
  descriptorAlign : s.call.descriptor.base.toNat % 8 = 0
  outputAlign : s.call.output.base.toNat % 8 = 0
  stackAlign : (s.view.reg 2#5).toNat % 16 = 0
  returnAlign : (s.view.reg 1#5).toNat % 2 = 0
  returnOutside : ¬s.call.executable.contains (s.view.reg 1#5) 1
  codeGrant : s.memory.canExec s.call.codeBase 76 = true
  outputGrant : s.memory.canWrite s.call.output.base 16 = true
  outputSeparateCode : s.call.output.disjoint s.call.executable
  outputSeparateDescriptor : s.call.output.disjoint s.call.descriptor
  outputSeparateInput : s.call.output.disjoint s.call.input
  registers : RegistersAgree s.machine s.view
  ram : RAMAgrees s.memory s.machine
  machineProfile : BareMachine s.machine
  isa : s.machine.regs.get? .misa = some 0x800000000014112d
  mseccfg : s.machine.regs.get? .mseccfg = some 0
  protection : placedImage s.call s.memory
  pc : s.view.pc = s.call.codeBase
  descriptor : s.view.reg 10#5 = s.call.descriptor.base
  output : s.view.reg 11#5 = s.call.output.base
  input : s.memory.read64 s.call.descriptor.base = s.call.input.base
  count : (s.memory.read64 (s.call.descriptor.base + 8#64)).toNat = s.call.bytes.length
  descriptorGrant : s.memory.canRead s.call.descriptor.base 16 = true
  inputGrant : ∀ j b, s.call.bytes[j]? = some b →
    let a := s.call.input.base + BitVec.ofNat 64 j
    s.memory.canRead a 1 = true ∧ s.memory.read8 a = b.toBitVec

end Snappy.ReadLength.RISCV64

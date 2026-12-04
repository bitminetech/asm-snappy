import SnappyProofs.Baseline
import SnappyProofs.Compress.ARM64Functional
import SnappyProofs.Compress.ARM64Scope
import SnappyProofs.Compress.ARM64PublicCall
import SnappyProofs.Compress.ARM64Outcome

namespace Snappy.Compress.ARM64

open Arm64

/-- Completion follows the active memory mapping and the exact linked code
regions, and stops at the original caller's external continuation. -/
def Runs (start finish : Invocation) (count : Nat) (trace : List Access) : Prop :=
  finish.place = start.place ∧ finish.cpu.status = .Running ∧ finish.cpu.pc = start.cpu.readReg64 .lr ∧
    NativePath start.cpu.pc count trace start.cpu finish.cpu

def Access.covers (event : Access) (a : Addr) : Prop :=
  ∃ i < event.bytes, a = event.base + BitVec.ofNat 64 i

def ConcurrentGrant (start : Invocation) (access : Access) : Prop :=
  ∀ a, access.covers a → ¬WritableByte start a ∧
    (access.kind = .write → ¬(ReadByte start a ∨ ExecByte start a))

def CallFootprint (start finish : Invocation) (trace : List Access) : Prop :=
  Granted start trace ∧
  (∀ a, ¬WritableByte start a → finish.cpu.mem.cells a = start.cpu.mem.cells a) ∧
  (∀ event ∈ trace, ∀ other, ConcurrentGrant start other →
    ¬∃ address, event.covers address ∧ other.covers address ∧ (event.kind = .write ∨ other.kind = .write))

def ABI (start finish : Invocation) : Prop :=
  ReturnedABI start finish.cpu ∧ finish.cpu.vregs = start.cpu.vregs

/-- The 128-byte frame and scratch/output allocations are call-local. The
unchanged projection includes the modeled OS trace and system state. -/
def expected : SnappyProofs.CoreContract Invocation (List Access) where
  entry := Entry
  runs := Runs
  bound := instructionBound
  reference := fun start finish => Reference start finish.cpu
  footprint := CallFootprint
  abi := ABI
  effects := fun start finish => EnvironmentPreserved start.cpu finish.cpu
  publicEq := PublicEq
  protectedEq := PublicEq
  sameOutcome := fun left right => SameOutcome left right left.cpu right.cpu

end Snappy.Compress.ARM64

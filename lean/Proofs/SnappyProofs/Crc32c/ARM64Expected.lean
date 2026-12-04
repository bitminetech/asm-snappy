import SnappyProofs.Baseline
import SnappyProofs.Crc32c.ARM64Public
import SnappyProofs.Crc32c.ARM64Footprint

namespace Snappy.Crc32c.ARM64

open Arm64

def Entry (s : State) : Prop :=
  (∃ bytes, CallInput s bytes) ∧ ∀ addr, outputByte s addr → ¬readByteOwned s addr

def Runs (s final : State) (count : Nat) (trace : List Event) : Prop :=
  count = trace.length ∧ Run s.pc trace s final

def Reference (s final : State) : Prop :=
  final.readReg64 .x0 = 0 ∧
    ∀ bytes, CallInput s bytes →
      final.mem = s.mem.write64 (output s)
        ((EthLib.Networking.Snappy.maskedCrc bytes).toBitVec.setWidth 64)

def WithinForeignRead (s : State) (a : Access) : Prop :=
  Within (fun addr => ¬outputByte s addr) a

def WithinForeignWrite (s : State) (a : Access) : Prop :=
  Within (fun addr => ¬readByteOwned s addr ∧ ¬outputByte s addr) a

def DisjointAccess (a b : Access) : Prop :=
  ∀ addr, Region a.addr a.size addr → ¬Region b.addr b.size addr

structure Footprint (s final : State) (trace : List Event) : Prop where
  frame : ∀ addr, ¬outputByte s addr → final.mem.cells addr = s.mem.cells addr
  owned : ∀ event ∈ trace, EventWithin s event
  independentFetch : ∀ event ∈ trace, ∀ a, WithinForeignWrite s a →
    DisjointAccess ⟨event.pc, 4⟩ a
  independentReads : ∀ event ∈ trace, ∀ access ∈ event.reads, ∀ a, WithinForeignWrite s a →
    DisjointAccess access a
  independentWrites : ∀ event ∈ trace, ∀ access ∈ event.writes, ∀ a,
    WithinForeignRead s a → DisjointAccess access a

def ABI (s final : State) : Prop :=
  callerView final = callerView s ∧ final.pc = s.readReg64 .lr ∧ final.status = .Running

def Effects (s final : State) : Prop :=
  final.trace = s.trace ∧ final.fs = s.fs ∧ final.oracleIdx = s.oracleIdx

/-- Keep the public payload and the caller's protected CPU and permission
state fixed, allowing distinct bytes in the output before the call. -/
structure ProtectedEq (left right : State) : Prop where
  view : PublicEq left right
  cpu : callerView left = callerView right
  grants : ∀ addr, readByteOwned left addr ∨ outputByte left addr →
    left.mem.perm addr = right.mem.perm addr

def OutcomeEq (left right : State) : Prop :=
  left.readReg64 .x0 = right.readReg64 .x0 ∧ left.pc = right.pc ∧
    left.status = right.status ∧ output left = output right ∧
    left.mem.read64 (output left) = right.mem.read64 (output right)

def expected : SnappyProofs.CoreContract State (List Event) where
  entry := Entry
  runs := Runs
  bound := fun s => 8 * (count s).toNat + 14
  reference := Reference
  footprint := Footprint
  abi := ABI
  effects := Effects
  publicEq := PublicEq
  protectedEq := ProtectedEq
  sameOutcome := OutcomeEq

end Snappy.Crc32c.ARM64

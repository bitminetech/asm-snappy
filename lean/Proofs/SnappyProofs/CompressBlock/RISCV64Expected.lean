import SnappyProofs.Baseline
import SnappyProofs.CompressBlock.RISCV64Cursor

noncomputable section

namespace Snappy.CompressBlock.RISCV64

open LeanRV64D SnappyProofs.RISCV64Scalar
open Snappy.Compress.RISCV64.Encoder
open Snappy.ReadLength.RISCV64 (Access Event Region)
open Snappy.GetUncompressedLength.RISCV64 (PermissionsAgree)
open Snappy.UncompressBlock.RISCV64 (OwnsEvents)

structure CallState where
  call : Call
  machine : RegisterMachine

def ownedEntry (s : CallState) : Prop :=
  s.machine = s.call.machine ∧ Entry image s.call

def callRuns (s t : CallState) (steps : Nat) (trace : List Event) : Prop :=
  t.call = s.call ∧ steps = trace.length ∧ Path image s.call.code trace s.machine t.machine ∧
    t.machine.regs.get? .PC = some (s.call.view.reg 1)

/-- The published cursor and encoded interval are observations of mapped
physical bytes through a view of the invocation's admitted permissions. -/
def ObservedBlock (s : Call) (m : RegisterMachine) (bytes : ByteArray) : Prop :=
  ∃ memory : Memory, PermissionsAgree s.memory memory ∧ RAMAgrees memory m ∧
    memory.read64 s.cursor = s.target + BitVec.ofNat 64 bytes.size ∧
    ∀ i byte, bytes.toList[i]? = some byte → memory.read8 (s.target + BitVec.ofNat 64 i) = byte.toBitVec

def callReference (s t : CallState) : Prop :=
  readGpr t.machine 10 = some 0#64 ∧
  ∃ bytes, ObservedBlock s.call t.machine bytes ∧
    SnappyReference.blockElementsEncoding s.call.input.toByteArray bytes ∧
    bytes.size ≤ s.call.input.length + s.call.input.length / 15 + 1

def ByteUsed (s : Call) (a : Addr) : Prop :=
  Writable s a 1 ∨ Readable s a 1 ∨ (image.region s.code).contains a 1

def Compatible (left right : Call) : Prop :=
  (∀ a, Writable left a 1 → ¬ByteUsed right a) ∧
    (∀ a, Writable right a 1 → ¬ByteUsed left a)

def ConcurrentFootprint (left right : List Event) : Prop :=
  ∀ event ∈ left, ∀ other ∈ right, ∀ a ∈ event, ∀ b ∈ other,
    a.kind = .write ∨ b.kind = .write → ∀ i < a.size, ∀ j < b.size,
      a.address + BitVec.ofNat 64 i ≠ b.address + BitVec.ofNat 64 j

structure CallFootprint (s t : CallState) (trace : List Event) : Prop where
  inScope : ∀ event ∈ trace, ∀ access ∈ event, Within image s.call access
  initialized : OwnsEvents (fun a => Borrowed s.call a 1) [] trace
  exactFrame : ∃ bytes, ObservedBlock s.call t.machine bytes ∧
    ∀ a, ¬s.call.cursorRegion.contains a 1 → ¬s.call.scratchRegion.contains a 1 →
      ¬s.call.stackRegion.contains a 1 → ¬(⟨s.call.target, bytes.size⟩ : Region).contains a 1 →
      t.machine.mem.get? a.toNat = s.machine.mem.get? a.toNat
  concurrent : ∀ {other ended count events}, ownedEntry other → callRuns other ended count events →
    Compatible s.call other.call → ConcurrentFootprint trace events

def callABI (s t : CallState) : Prop :=
  (∀ r, Preserved r → readGpr t.machine r = some (s.call.view.reg r)) ∧
    t.machine.regs.get? .PC = some (s.call.view.reg 1)

def callEffects (s t : CallState) : Prop :=
  SystemRegistersAgree s.machine t.machine

def publicEq (s t : CallState) : Prop := PublicEq s.call t.call

def sameOutcome (s t : CallState) : Prop :=
  readGpr s.machine 10 = readGpr t.machine 10 ∧
    ∃ bytes, ObservedBlock s.call s.machine bytes ∧ ObservedBlock t.call t.machine bytes

def contract : SnappyProofs.CoreContract CallState (List Event) where
  entry := ownedEntry
  runs := callRuns
  bound := fun s => retirementBound s.call.input.length
  reference := callReference
  footprint := CallFootprint
  abi := callABI
  effects := callEffects
  publicEq := publicEq
  protectedEq := publicEq
  sameOutcome := sameOutcome

/-- The independently evaluated contract for the linked RV64 raw encoder. -/
def expected : Prop := SnappyProofs.Equal contract

end Snappy.CompressBlock.RISCV64

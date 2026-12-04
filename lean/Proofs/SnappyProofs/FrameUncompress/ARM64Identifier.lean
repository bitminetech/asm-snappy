import SnappyProofs.FrameUncompress.ARM64ChunkBounds
import SnappyProofs.FrameUncompress.ARM64Header
import SnappyReference.Frame

namespace Snappy.FrameUncompress.ARM64

open Arm64
open Snappy.UncompressBlock.ARM64 (subtract_zero)
open EthLib.Networking.Snappy (streamIdentifier)

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

/-- The two machine comparisons cover precisely the six bytes of the pinned
EthLib stream identifier body. -/
theorem identifierWords (a b c d e f : UInt8) :
    packedHeader a b c d = 0x50614e73#32 ∧ f.toBitVec ++ e.toBitVec = 0x5970#16 ↔
      [a, b, c, d, e, f] = streamIdentifier.drop 4 := by
  change _ ↔ [a, b, c, d, e, f] = [0x73, 0x4e, 0x61, 0x50, 0x70, 0x59]
  constructor
  · intro words
    have first := congrArg BitVec.toNat words.1
    have second := congrArg BitVec.toNat words.2
    simp only [packedHeader, BitVec.toNat_append_eq_mul_add, UInt8.toNat_toBitVec] at first second
    change ((d.toNat * 256 + c.toNat) * 256 + b.toNat) * 256 + a.toNat = 0x50614e73 at first
    change f.toNat * 256 + e.toNat = 0x5970 at second
    have aRange : a.toNat < 256 := a.toBitVec.isLt
    have bRange : b.toNat < 256 := b.toBitVec.isLt
    have cRange : c.toNat < 256 := c.toBitVec.isLt
    have dRange : d.toNat < 256 := d.toBitVec.isLt
    have eRange : e.toNat < 256 := e.toBitVec.isLt
    have fRange : f.toNat < 256 := f.toBitVec.isLt
    have sa : a.toNat = 0x73 := by omega
    have sb : b.toNat = 0x4e := by omega
    have sc : c.toNat = 0x61 := by omega
    have sd : d.toNat = 0x50 := by omega
    have se : e.toNat = 0x70 := by omega
    have sf : f.toNat = 0x59 := by omega
    rw [show a = (0x73 : UInt8) from UInt8.toNat_inj.mp sa,
      show b = (0x4e : UInt8) from UInt8.toNat_inj.mp sb,
      show c = (0x61 : UInt8) from UInt8.toNat_inj.mp sc,
      show d = (0x50 : UInt8) from UInt8.toNat_inj.mp sd,
      show e = (0x70 : UInt8) from UInt8.toNat_inj.mp se,
      show f = (0x59 : UInt8) from UInt8.toNat_inj.mp sf]
  · intro list
    simp only [List.cons.injEq, and_true] at list
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := list
    exact ⟨rfl, rfl⟩

theorem branchDifferent (base : Addr) (s : State) (dst src : Reg) (value delta : Addr) :
    let compared := subtractFlags s dst src value
    (program base).evalInst (.bCond .NE delta) compared =
      compared.setPC (compared.pc + if s.readReg64 src = value then 4#64 else delta) := by
  dsimp only
  have zero : (subtractFlags s dst src value).pstate.z = (s.readReg64 src == value) := subtract_zero _ _
  by_cases same : s.readReg64 src = value <;>
    simp [Program.evalInst, execInstWithSvc, ConditionHolds, State.advancePC, State.setPC, zero, same]

def identifierLengthTest (base : Addr) (s : State) : State :=
  (subtractFlags s .xzr .x28 6#64).setPC (base + if s.readReg64 .x28 = 6#64 then 416#64 else 504#64)

theorem checkIdentifierLength {base : Addr} {s : State} (image : Loaded base s.mem) (running : s.status = .Running)
    (pc : s.pc = base + 408#64) :
    ∃ rows, WrapperSteps base rows s (identifierLengthTest base s) ∧ rows.length = 2 ∧
      rows.map (fun row => row.1.val) = [102, 103] := by
  let compared := subtractFlags s .xzr .x28 6#64
  have branchPC : compared.pc = base + 412#64 := by
    simp [compared, subtractFlags, State.advancePC, State.writeReg64, State.setPState, pc, BitVec.add_assoc]
  have first := WrapperSteps.one (s := s) ⟨102, by decide⟩ pc (by decide +kernel) image running
    (subtractImmediate base s .xzr .x28 6)
  have action : (program base).evalInst (.bCond .NE 92) compared = identifierLengthTest base s := by
    have branch := branchDifferent base s .xzr .x28 6#64 92
    change (program base).evalInst (.bCond .NE 92) compared =
      compared.setPC (compared.pc + if s.readReg64 .x28 = 6#64 then 4#64 else 92#64) at branch
    rw [branch, branchPC]
    by_cases same : s.readReg64 .x28 = 6#64 <;> simp [identifierLengthTest, compared, same, BitVec.add_assoc]
  have second := WrapperSteps.one (s := compared) ⟨103, by decide⟩ branchPC (by decide +kernel) image running action
  exact ⟨_, first.append second, rfl, rfl⟩

end Snappy.FrameUncompress.ARM64

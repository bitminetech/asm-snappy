import SnappyProofs.CompressBlock.ARM64Prefix

namespace Snappy.CompressBlock.ARM64

open Arm64

/-- A register liveness mask, including condition flags and SP. -/
abbrev LiveMask := BitVec 33

def reg : Reg → LiveMask
  | .gpr i => 1 <<< i.toNat
  | .xzr => 0
  | .sp => 1 <<< 32

def flags : LiveMask := 1 <<< 31

def addressReads : AddrMode → LiveMask
  | .Offset b _ | .UnscaledOffset b _ | .PreIndex b _ | .PostIndex b _ => reg b
  | .RegOffset b i _ _ => reg b ||| reg i

private def writeback : AddrMode → LiveMask
  | .PreIndex b _ | .PostIndex b _ => reg b
  | _ => 0

private def addFlags : AddSubOp → LiveMask
  | .ADDS | .SUBS => flags
  | _ => 0

private def logicalFlags : LogicalOp → LiveMask
  | .ANDS | .BICS => flags
  | _ => 0

def registersRead : Instr → LiveMask
  | .addSubImm _ _ _ rn _ _ => reg rn
  | .addSubShift _ _ _ rn rm _ _ => reg rn ||| reg rm
  | .logicalImm _ _ _ rn _ => reg rn
  | .logicalShift _ _ _ rn rm _ _ => reg rn ||| reg rm
  | .moveWide _ .MOVK rd _ _ => reg rd
  | .moveWide .. => 0
  | .bitfield _ .BFM rd rn _ _ => reg rd ||| reg rn
  | .bitfield _ _ _ rn _ _ => reg rn
  | .b _ => 0
  | .bCond _ _ => flags
  | .cbz _ _ rt _ | .ret rt => reg rt
  | .dataProc2 _ _ _ rn rm => reg rn ||| reg rm
  | .dataProc3 _ _ _ rn rm ra => reg rn ||| reg rm ||| reg ra
  | .ldr _ _ _ _ a | .ldp _ _ _ _ a => addressReads a
  | .str _ r a => reg r ||| addressReads a
  | .stp _ r r' a => reg r ||| reg r' ||| addressReads a
  | _ => ~~~0

def registersWritten : Instr → LiveMask
  | .addSubImm _ op rd _ _ _ | .addSubShift _ op rd _ _ _ _ => reg rd ||| addFlags op
  | .logicalImm _ op rd _ _ | .logicalShift _ op rd _ _ _ _ => reg rd ||| logicalFlags op
  | .moveWide _ _ rd _ _ | .bitfield _ _ rd _ _ _
  | .dataProc2 _ _ rd _ _ | .dataProc3 _ _ rd _ _ _ => reg rd
  | .ldr _ _ _ rt a => reg rt ||| writeback a
  | .ldp _ _ rt r' a => reg rt ||| reg r' ||| writeback a
  | .str _ _ a | .stp _ _ _ a => writeback a
  | _ => 0

def branchIndex (index : Nat) (offset : Addr) : Nat :=
  (BitVec.ofNat 64 (4 * index) + offset).toNat / 4

def successors (index : Nat) : Instr → List Nat
  | .b offset => [branchIndex index offset]
  | .bCond _ offset | .cbz _ _ _ offset => [index + 1, branchIndex index offset]
  | .ret _ => []
  | _ => [index + 1]

def needed (live : Array LiveMask) (index : Nat) (op : Instr) : LiveMask :=
  let future := (successors index op).foldl (fun acc i => acc ||| live[i]!) 0
  registersRead op ||| (future &&& (~~~registersWritten op))

/-- Fixed point of the backwards register dependencies of the linked
leaf. Its certificate below is evaluated on the actual ARM decoder. -/
def liveRegisters : Array LiveMask := #[
  0x040000007#33, 0x04000001e#33, 0x04000003e#33, 0x0c000003e#33, 0x04000003e#33, 0x04000007e#33, 0x0400000fe#33, 0x0c00000fe#33,
  0x0400000fe#33, 0x0c00000fe#33, 0x0400000fe#33, 0x0400000fe#33, 0x0400000fe#33, 0x0400000fe#33, 0x0400100fe#33, 0x04003007e#33,
  0x04003007e#33, 0x0c003007e#33, 0x04000007e#33, 0x04000107e#33, 0x04000107e#33, 0x04000117e#33, 0x04000137e#33, 0x04000177e#33,
  0x04001177e#33, 0x04001177e#33, 0x040001f7e#33, 0x040003f7e#33, 0x040007b7e#33, 0x040003f7e#33, 0x040013f7e#33, 0x040017f7e#33,
  0x040007f7e#33, 0x0c0007f7e#33, 0x040007f7e#33, 0x04000ff7e#33, 0x04000f77e#33, 0x04001f77e#33, 0x04001f77e#33, 0x04000ff7e#33,
  0x04001ff7e#33, 0x04003ff7e#33, 0x0c000ff7e#33, 0x04000977e#33, 0x04001977e#33, 0x04001977e#33, 0x0c001977e#33, 0x04001977e#33,
  0x04003977e#33, 0x04001977e#33, 0x04001977e#33, 0x0c001977e#33, 0x04001977e#33, 0x04003977e#33, 0x04001977e#33, 0x04001977e#33,
  0x04001977e#33, 0x04003977e#33, 0x04001977e#33, 0x04001977e#33, 0x04001977e#33, 0x04003957e#33, 0x0c003957e#33, 0x04003957e#33,
  0x04003957f#33, 0x04003957e#33, 0x04003957e#33, 0x04003957e#33, 0x04003957e#33, 0x04003957f#33, 0x04003957e#33, 0x04003957e#33,
  0x04000957e#33, 0x0400095fe#33, 0x0400095fe#33, 0x0400195fe#33, 0x0c00195fe#33, 0x0400195fe#33, 0x0400395fe#33, 0x0400395ff#33,
  0x0c00195fe#33, 0x0400195fe#33, 0x0400195fe#33, 0x0400195fe#33, 0x0400095fe#33, 0x0400115fe#33, 0x04003157e#33, 0x0c003157e#33,
  0x04003157e#33, 0x04003157f#33, 0x04003157e#33, 0x04003157e#33, 0x04003157e#33, 0x04003157e#33, 0x0c003157e#33, 0x04003157e#33,
  0x04003157f#33, 0x04003157e#33, 0x04003157e#33, 0x04003157e#33, 0x0c003157e#33, 0x04003157e#33, 0x0c003157e#33, 0x04003157e#33,
  0x04003157f#33, 0x04003157f#33, 0x04003157f#33, 0x04001157f#33, 0x04001157f#33, 0x04001157e#33, 0x04000157e#33, 0x04003157e#33,
  0x04003157e#33, 0x04001157f#33, 0x04001157f#33, 0x04001157e#33, 0x04000157e#33, 0x04000177e#33, 0x0c000177e#33, 0x04000177e#33,
  0x04001177e#33, 0x04001177e#33, 0x04003177e#33, 0x04003177e#33, 0x04003177f#33, 0x04001177e#33, 0x04001177e#33, 0x04003177e#33,
  0x04003177e#33, 0x04003977e#33, 0x04001977e#33, 0x04001977f#33, 0x0c001977e#33, 0x04001177e#33, 0x04001177e#33, 0x04001177e#33,
  0x040001f7e#33, 0x040001f7e#33, 0x04000023c#33, 0x04000063c#33, 0x0c000062c#33, 0x04000062c#33, 0x04001022c#33, 0x04001022c#33,
  0x0c001022c#33, 0x04001022c#33, 0x04003022c#33, 0x04001022c#33, 0x04001022c#33, 0x0c001022c#33, 0x04001022c#33, 0x04003022c#33,
  0x04001022c#33, 0x04001022c#33, 0x04001022c#33, 0x04003022c#33, 0x04001022c#33, 0x04001022c#33, 0x04001022c#33, 0x040030024#33,
  0x0c0030024#33, 0x040030024#33, 0x040030025#33, 0x040030024#33, 0x040030024#33, 0x040030024#33, 0x040030024#33, 0x040030025#33,
  0x040030024#33, 0x040030024#33, 0x040000024#33, 0x04000003c#33, 0x04000003c#33, 0x04000023c#33, 0x04000062c#33, 0x04001022c#33,
  0x04001022c#33, 0x0c001022c#33, 0x04001022c#33, 0x04003022c#33, 0x04001022c#33, 0x04001022c#33, 0x0c001022c#33, 0x04001022c#33,
  0x04003022c#33, 0x04001022c#33, 0x04001022c#33, 0x04001022c#33, 0x04003022c#33, 0x04001022c#33, 0x04001022c#33, 0x04001022c#33,
  0x040030024#33, 0x0c0030024#33, 0x040030024#33, 0x040030025#33, 0x040030024#33, 0x040030024#33, 0x040030024#33, 0x040030024#33,
  0x040030025#33, 0x040030024#33, 0x040030024#33, 0x040000024#33, 0x040000000#33, 0x040000000#33
]

private def validLiveSite (i : Fin Image.arm64Words.length) : Bool :=
  match decode Image.arm64Words[i] with
  | none => false
  | some op =>
      ((successors i.val op).all fun n => decide (n < Image.arm64Words.length)) &&
        (needed liveRegisters i.val op &&& liveRegisters[i.val]! == needed liveRegisters i.val op)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
private theorem checkedLiveSites : ∀ i : Fin Image.arm64Words.length, validLiveSite i = true := by
  decide +kernel

/-- Each decoded instruction's input registers, and everything live
past each possible successor that this instruction leaves intact, are
live before the instruction. -/
theorem site_liveness {i : Fin Image.arm64Words.length} {op : Instr}
    (decoded : decode Image.arm64Words[i] = some op) :
    (successors i.val op).all (fun n => decide (n < Image.arm64Words.length)) = true ∧
      needed liveRegisters i.val op &&& liveRegisters[i.val]! = needed liveRegisters i.val op := by
  have valid := checkedLiveSites i
  unfold validLiveSite at valid
  rw [decoded] at valid
  simp only [Bool.and_eq_true] at valid
  obtain ⟨targets, mask⟩ := valid
  exact ⟨targets, beq_iff_eq.mp mask⟩

theorem entry_liveness : liveRegisters[0]! = reg .x0 ||| reg .x1 ||| reg .x2 ||| reg .lr := by
  decide +kernel

end Snappy.CompressBlock.ARM64

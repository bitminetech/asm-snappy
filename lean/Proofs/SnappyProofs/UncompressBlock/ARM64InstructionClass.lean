import SnappyProofs.UncompressBlock.ARM64Live

namespace Snappy.UncompressBlock.ARM64

open Arm64

/-- Reduce the full ISA to the operations used by this image. Proofs over this
type only have to unfold the model for constructors that occur here. -/
inductive LocalInstruction : Instr → Prop where
  | b {offset} : LocalInstruction (.b offset)
  | bCond {condition offset} : LocalInstruction (.bCond condition offset)
  | cbz {width nonzero reg offset} : LocalInstruction (.cbz width nonzero reg offset)
  | ret {reg} : LocalInstruction (.ret reg)
  | addSubImm {width op dst source imm shift} : LocalInstruction (.addSubImm width op dst source imm shift)
  | addSubShift {width op dst left right shift amount} :
      LocalInstruction (.addSubShift width op dst left right shift amount)
  | logicalImm {width op dst source mask} : LocalInstruction (.logicalImm width op dst source mask)
  | logicalShift {width op dst left right shift amount} :
      LocalInstruction (.logicalShift width op dst left right shift amount)
  | dataProc2 {width op dst left right} : LocalInstruction (.dataProc2 width op dst left right)
  | moveWide {width op dst imm amount} : LocalInstruction (.moveWide width op dst imm amount)
  | bitfield {width op dst source rotation mask} : LocalInstruction (.bitfield width op dst source rotation mask)
  | ldp {width signed first second address} : LocalInstruction (.ldp width signed first second address)
  | ldr {width size signed dst address} : LocalInstruction (.ldr width size signed dst address)
  | str {size src address} : LocalInstruction (.str size src address)

theorem local_instruction_of_permitted {instruction : Instr} (allowed : permitted instruction = true) :
    LocalInstruction instruction := by
  cases instruction <;> first | contradiction | constructor

end Snappy.UncompressBlock.ARM64

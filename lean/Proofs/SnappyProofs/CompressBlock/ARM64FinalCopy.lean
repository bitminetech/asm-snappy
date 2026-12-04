import SnappyProofs.CompressBlock.ARM64EmitFrame
import SnappyProofs.CompressBlock.ARM64CopyStores
import SnappyProofs.CompressBlock.ARM64CopyGuards
import SnappyProofs.CompressBlock.CopyTags

namespace Snappy.CompressBlock.ARM64
open Arm64

private def previousLength : Instr := .addSubImm .W64 .SUB .x17 .x17 1 false
private def shiftLongTag : Instr := .bitfield .W64 .UBFM .x0 .x17 62 61
private def setLongTagClass : Instr := .logicalImm .W64 .ORR .x0 .x0 2

private theorem subtract_literal (x : Addr) (imm : BitVec 12) :
    (evalAddSub .W64 .SUB x (imm.zeroExtend 64) none).1 = x - imm.zeroExtend 64 := by
  apply BitVec.eq_of_toNat_eq
  let y := imm.zeroExtend 64
  change ((1#65 + ((~~~y).setWidth 65 + x.setWidth 65)).setWidth 64).toNat = _
  simp only [BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_not]
  have xFit := x.isLt
  have yFit := y.isLt
  have yValue : y.toNat = imm.toNat % 2 ^ 64 := BitVec.toNat_setWidth 64 imm
  have one : (1#65).toNat = 1 := rfl
  rw [one, ← yValue]
  omega

def copyTwoTagWord (len : Addr) : Addr :=
  ((len - 1) <<< 2) ||| 2

private theorem bitfield_lsl (dst src : Addr) :
    evalBitfield .W64 .UBFM dst src 62 61 = src <<< 2 := by
  have ubfm : ((BitfieldOp.UBFM : BitfieldOp) == .UBFM) = true := rfl
  have other : ((BitfieldOp.UBFM : BitfieldOp) == .SBFM) = false := rfl
  simp [evalBitfield, ubfm, other]

/-- The final wide-offset copy forms its tag from remaining length
minus one, then adds the copy-two tag class. -/
theorem final_copy_two_tag {base : Addr} {s : State} (loaded : HasImage base s.mem)
    (running : s.status = .Running) (pc : s.pc = base + 444#64) :
    ∃ st, CountedEmitSteps base s st 3 ∧ st.pc = base + 456#64 ∧ st.mem = s.mem ∧
      st.status = .Running ∧ st.readReg64 .x0 = copyTwoTagWord (s.readReg64 .x17) ∧
      st.readReg64 .x5 = s.readReg64 .x5 ∧ st.readReg64 .x16 = s.readReg64 .x16 := by
  let len := s.readReg64 .x17
  let reduced := (s.writeReg64 .x17 (len - 1)).advancePC
  have reduce := emitAt (s := s) (index := ⟨111, by rw [Image.arm64_size]; decide⟩)
    (inst := previousLength) loaded running pc (by decide +kernel)
  have reduceEval : (program base).evalInst previousLength s = reduced := by
    change (s.writeReg64 .x17 (evalAddSub .W64 .SUB len (BitVec.zeroExtend 64 1#12) none).1).advancePC = _
    rw [subtract_literal]
    rfl
  rw [reduceEval] at reduce
  have reducedPC : reduced.pc = base + 448#64 := by
    change s.pc + 4#64 = _
    rw [pc, BitVec.add_assoc]
    rfl
  let shifted := (reduced.writeReg64 .x0 ((len - 1) <<< 2)).advancePC
  have shift := emitAt (s := reduced) (index := ⟨112, by rw [Image.arm64_size]; decide⟩)
    (inst := shiftLongTag) loaded running reducedPC (by decide +kernel)
  have shiftEval : (program base).evalInst shiftLongTag reduced = shifted := by
    change (reduced.writeReg64 .x0 (evalBitfield .W64 .UBFM (s.readReg64 .x0) (len - 1) 62 61)).advancePC = _
    rw [bitfield_lsl]
  rw [shiftEval] at shift
  have shiftedPC : shifted.pc = base + 452#64 := by
    change reduced.pc + 4#64 = _
    rw [reducedPC, BitVec.add_assoc]
    rfl
  let finish := (shifted.writeReg64 .x0 (copyTwoTagWord len)).advancePC
  have tag : EmitStep base shifted finish :=
    emitAt (s := shifted) (index := ⟨113, by rw [Image.arm64_size]; decide⟩)
      (inst := setLongTagClass) loaded running shiftedPC (by decide +kernel)
  have finalPC : finish.pc = base + 456#64 := by
    change shifted.pc + 4#64 = _
    rw [shiftedPC, BitVec.add_assoc]
    rfl
  exact ⟨finish, .step reduce (.step shift (.step tag (.refl _))), finalPC,
    rfl, running, rfl, rfl, rfl⟩


private def highOffset : Instr := .bitfield .W64 .UBFM .x0 .x16 8 63
private def positionHigh : Instr := .bitfield .W64 .UBFM .x0 .x0 59 58
private def shortLength : Instr := .addSubImm .W64 .SUB .x17 .x17 4 false
private def mergeLength : Instr := .logicalShift .W64 .ORR .x0 .x0 .x17 .LSL 2
private def setShortTagClass : Instr := .logicalImm .W64 .ORR .x0 .x0 1

def copyOneTagWord (offset len : Addr) : Addr :=
  (((offset >>> 8) <<< 5) ||| ((len - 4) <<< 2)) ||| 1

/-- The final compact tag packs the upper offset bits, the length minus
four, and its one-byte-offset tag class into a byte. -/
theorem final_copy_one_tag {base : Addr} {s : State} (loaded : HasImage base s.mem)
    (running : s.status = .Running) (pc : s.pc = base + 412#64) :
    ∃ st, CountedEmitSteps base s st 5 ∧ st.pc = base + 432#64 ∧ st.mem = s.mem ∧
      st.status = .Running ∧ st.readReg64 .x0 = copyOneTagWord (s.readReg64 .x16) (s.readReg64 .x17) ∧
      st.readReg64 .x5 = s.readReg64 .x5 ∧ st.readReg64 .x16 = s.readReg64 .x16 := by
  let offset := s.readReg64 .x16
  let len := s.readReg64 .x17
  let high := (s.writeReg64 .x0 (offset >>> 8)).advancePC
  have takeHigh := emitAt (s := s) (index := ⟨103, by rw [Image.arm64_size]; decide⟩)
    (inst := highOffset) loaded running pc (by decide +kernel)
  have takeEval : (program base).evalInst highOffset s = high := by
    have bitfield (x y : Addr) : evalBitfield .W64 .UBFM x y 8 63 = y >>> 8 := by
      have ubfm : ((BitfieldOp.UBFM : BitfieldOp) == .UBFM) = true := rfl
      simp [evalBitfield, ubfm]
    change (s.writeReg64 .x0 (evalBitfield .W64 .UBFM (s.readReg64 .x0) offset 8 63)).advancePC = _
    rw [bitfield]
  rw [takeEval] at takeHigh
  have highPC : high.pc = base + 416#64 := by
    change s.pc + 4#64 = _
    rw [pc, BitVec.add_assoc]
    rfl
  let shift := (high.writeReg64 .x0 ((offset >>> 8) <<< 5)).advancePC
  have shiftHigh := emitAt (s := high) (index := ⟨104, by rw [Image.arm64_size]; decide⟩)
    (inst := positionHigh) loaded running highPC (by decide +kernel)
  have shiftEval : (program base).evalInst positionHigh high = shift := by
    have bitfield (x : Addr) : evalBitfield .W64 .UBFM x x 59 58 = x <<< 5 := by
      have ubfm : ((BitfieldOp.UBFM : BitfieldOp) == .UBFM) = true := rfl
      have other : ((BitfieldOp.UBFM : BitfieldOp) == .SBFM) = false := rfl
      simp [evalBitfield, ubfm, other]
    change (high.writeReg64 .x0 (evalBitfield .W64 .UBFM
      (offset >>> 8) (offset >>> 8) 59 58)).advancePC = _
    rw [bitfield]
  rw [shiftEval] at shiftHigh
  have shiftPC : shift.pc = base + 420#64 := by
    change high.pc + 4#64 = _
    rw [highPC, BitVec.add_assoc]
    rfl
  let reduced := (shift.writeReg64 .x17 (len - 4)).advancePC
  have reduce := emitAt (s := shift) (index := ⟨105, by rw [Image.arm64_size]; decide⟩)
    (inst := shortLength) loaded running shiftPC (by decide +kernel)
  have reduceEval : (program base).evalInst shortLength shift = reduced := by
    change (shift.writeReg64 .x17 (evalAddSub .W64 .SUB len (BitVec.zeroExtend 64 4#12) none).1).advancePC = _
    rw [subtract_literal]
    rfl
  rw [reduceEval] at reduce
  have reducedPC : reduced.pc = base + 424#64 := by
    change shift.pc + 4#64 = _
    rw [shiftPC, BitVec.add_assoc]
    rfl
  let merged := (reduced.writeReg64 .x0 (((offset >>> 8) <<< 5) ||| ((len - 4) <<< 2))).advancePC
  have merge : EmitStep base reduced merged :=
    emitAt (s := reduced) (index := ⟨106, by rw [Image.arm64_size]; decide⟩)
      (inst := mergeLength) loaded running reducedPC (by decide +kernel)
  have mergePC : merged.pc = base + 428#64 := by
    change reduced.pc + 4#64 = _
    rw [reducedPC, BitVec.add_assoc]
    rfl
  let finish := (merged.writeReg64 .x0 (copyOneTagWord offset len)).advancePC
  have tag : EmitStep base merged finish :=
    emitAt (s := merged) (index := ⟨107, by rw [Image.arm64_size]; decide⟩)
      (inst := setShortTagClass) loaded running mergePC (by decide +kernel)
  have finalPC : finish.pc = base + 432#64 := by
    change merged.pc + 4#64 = _
    rw [mergePC, BitVec.add_assoc]
    rfl
  exact ⟨finish, .step takeHigh (.step shiftHigh (.step reduce (.step merge (.step tag (.refl _))))),
    finalPC, rfl, running, rfl, rfl, rfl⟩


theorem copyTwoTagWord_ref (length : Addr) (positive : 1 ≤ length.toNat) (fit : length.toNat ≤ 64) :
    (copyTwoTagWord length).toNat = copyTwoTag length.toNat := by
  unfold copyTwoTagWord copyTwoTag
  rw [BitVec.toNat_or, BitVec.toNat_shiftLeft,
    BitVec.toNat_sub_of_le (show (1 : Addr).toNat ≤ length.toNat from positive)]
  change ((((length.toNat - 1) <<< 2) % 2 ^ 64) ||| 2) = _
  have bound : (length.toNat - 1) <<< 2 < 2 ^ 64 := by rw [Nat.shiftLeft_eq]; omega
  rw [Nat.mod_eq_of_lt bound]

theorem copyOneTagWord_ref (offset length : Addr) (minLength : 4 ≤ length.toNat)
    (maxLength : length.toNat ≤ 11) (fitOffset : offset.toNat < 2048) :
    (copyOneTagWord offset length).toNat = copyOneTag offset.toNat length.toNat := by
  unfold copyOneTagWord copyOneTag
  simp only [BitVec.toNat_or, BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight,
    BitVec.toNat_sub_of_le (show (4 : Addr).toNat ≤ length.toNat from minLength)]
  change (((((offset.toNat >>> 8) <<< 5) % 2 ^ 64) ||| (((length.toNat - 4) <<< 2) % 2 ^ 64)) ||| 1) = _
  have upperBits : ((offset.toNat >>> 8) <<< 5) < 2 ^ 64 := by
    rw [Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
    omega
  have lengthBits : (length.toNat - 4) <<< 2 < 2 ^ 64 := by
    rw [Nat.shiftLeft_eq]
    omega
  rw [Nat.mod_eq_of_lt upperBits, Nat.mod_eq_of_lt lengthBits]

end Snappy.CompressBlock.ARM64

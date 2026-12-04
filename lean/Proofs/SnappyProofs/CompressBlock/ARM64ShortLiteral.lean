import SnappyProofs.CompressBlock.ARM64LiteralSites
import EthLib.Networking.Snappy.Block

namespace Snappy.CompressBlock.ARM64

open Arm64

private def cmpLiteralWidth : Instr := .addSubImm .W64 .SUBS .xzr .x16 60 false
private def branchLongLiteral : Instr := .bCond .CS 0x10#64
private def shiftTag : Instr := .bitfield .W32 .UBFM .x17 .x16 30 29
private def storeTag : Instr := .str .B8 .x17 (.PostIndex .x5 1)
private def skipLongLiteral : Instr := .b 0x28#64

def tagByte (lengthMinusOne : Addr) : BitVec 8 :=
  (lengthMinusOne <<< 2).truncate 8

theorem tagByte_reference (length : Nat) (short : length ≤ 60) :
    EthLib.Networking.Snappy.literalHeader length =
      [UInt8.ofBitVec (tagByte (BitVec.ofNat 64 (length - 1)))] := by
  have width : length - 1 < 60 := by omega
  simp only [EthLib.Networking.Snappy.literalHeader, width, ↓reduceIte, List.cons.injEq, and_true]
  congr 1
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  omega

def afterShortTag (s : State) : Memory :=
  s.mem.write8 (s.readReg64 .x5) (tagByte (s.readReg64 .x16))

/-- Exactly five linked instructions compare the literal length, write
the one-byte tag, advance the output pointer, and skip the long forms. -/
theorem tag_steps {base : Addr} {site : LiteralSite} {s : State} (loaded : HasImage base s.mem)
    (running : s.status = .Running) (pc : s.pc = site.pc base 2)
    (short : (s.readReg64 .x16).toNat < 60)
    (writable : s.mem.canWrite (s.readReg64 .x5) 1 = true)
    (storePreservesCode : HasImage base (afterShortTag s)) :
    ∃ st, CountedEmitSteps base s st 5 ∧ st.pc = site.pc base 16 ∧
      st.mem = afterShortTag s ∧ st.readReg64 .x5 = s.readReg64 .x5 + 1 ∧
      st.readReg64 .x16 = s.readReg64 .x16 ∧ st.status = .Running ∧
      st.readReg64 .x3 = s.readReg64 .x3 ∧ st.readReg64 .x9 = s.readReg64 .x9 ∧
      ReturnContext s st := by
  let compared := (program base).evalInst cmpLiteralWidth s
  have cmp : EmitStep base s compared :=
    literal_site_step (site := site) (i := ⟨2, by decide⟩)
      (inst := cmpLiteralWidth) loaded running pc (by decide +kernel)
  have comparedPC : compared.pc = site.pc base 3 := by
    change s.pc + 4#64 = _
    rw [pc]
    exact site.move_pc base (by decide +kernel)
  have carry : compared.pstate.c = false := by
    change (evalAddSub .W64 .SUBS (s.readReg64 .x16) 60#64 none).2.get!.c = false
    rw [Snappy.ReadLength.ARM64.compare_carry]
    exact decide_eq_false (by simp; omega)
  let proceed := compared.advancePC
  have branch := literal_site_step (s := compared) (site := site) (i := ⟨3, by decide⟩)
    (inst := branchLongLiteral) loaded running comparedPC (by decide +kernel)
  have evalBranch : (program base).evalInst branchLongLiteral compared = proceed := by
    change (if compared.pstate.c then compared.setPC (compared.pc + 0x10#64) else compared.advancePC) = _
    rw [carry]
    rfl
  rw [evalBranch] at branch
  have proceedPC : proceed.pc = site.pc base 4 := by
    change compared.pc + 4#64 = _
    rw [comparedPC]
    exact site.move_pc base (by decide +kernel)
  let shifted := (program base).evalInst shiftTag proceed
  have shift : EmitStep base proceed shifted :=
    literal_site_step (s := proceed) (site := site) (i := ⟨4, by decide⟩)
      (inst := shiftTag) loaded running proceedPC (by decide +kernel)
  have shiftedPC : shifted.pc = site.pc base 5 := by
    change proceed.pc + 4#64 = _
    rw [proceedPC]
    exact site.move_pc base (by decide +kernel)
  have tagValue (dst n : Addr) : ((evalBitfield .W32 .UBFM (dst.truncate 32 |>.zeroExtend 64)
      (n.truncate 32 |>.zeroExtend 64) 30 29).truncate 32 |>.zeroExtend 64 |>.truncate 8) =
        tagByte n := by
    have ubfm : ((BitfieldOp.UBFM : BitfieldOp) == .UBFM) = true := rfl
    have notSbfm : ((BitfieldOp.UBFM : BitfieldOp) == .SBFM) = false := rfl
    simp [evalBitfield, tagByte, ubfm, notSbfm] <;> bv_normalize
  have tag : (shifted.readReg64 .x17).truncate 8 = tagByte (s.readReg64 .x16) := by
    exact tagValue (s.readReg64 .x17) (s.readReg64 .x16)
  let stored := ((shifted.setMem (afterShortTag s)).writeReg64 .x5 (s.readReg64 .x5 + 1)).advancePC
  have store := literal_site_step (s := shifted) (site := site) (i := ⟨5, by decide⟩)
    (inst := storeTag) loaded running shiftedPC (by decide +kernel)
  have evalStore : (program base).evalInst storeTag shifted = stored := by
    have cursor : shifted.readReg64 .x5 = s.readReg64 .x5 := rfl
    have sameMem : shifted.mem = s.mem := rfl
    simp [Program.evalInst, storeTag, execInstWithSvc, checkAddrSPAligned, checkRegSPAligned,
      AddrMode.baseReg, Reg.x5, evalAddrMode, MemWidth.bytes, cursor, sameMem, writable,
      Memory.writeSized, tag, stored, afterShortTag]
  rw [evalStore] at store
  have storedPC : stored.pc = site.pc base 6 := by
    change shifted.pc + 4#64 = _
    rw [shiftedPC]
    exact site.move_pc base (by decide +kernel)
  let finish := stored.setPC (site.pc base 16)
  have next := literal_site_step (s := stored) (site := site) (i := ⟨6, by decide⟩)
    (inst := skipLongLiteral) storePreservesCode running storedPC (by decide +kernel)
  have evalNext : (program base).evalInst skipLongLiteral stored = finish := by
    change stored.setPC (stored.pc + 0x28#64) = _
    rw [storedPC, site.move_pc base (startIndex := 6) (endIndex := 16) (by decide +kernel)]
  rw [evalNext] at next
  exact ⟨finish, .step cmp (.step branch (.step shift (.step store (.step next (.refl _))))),
    rfl, rfl, rfl, rfl, running, rfl, rfl, ⟨rfl, rfl, rfl⟩⟩


/-- The linked literal payload setup restores the full count and forms
the input address from the span base and pending literal start. -/
theorem literal_payload_setup {base : Addr} {site : LiteralSite} {s : State} (loaded : HasImage base s.mem)
    (running : s.status = .Running) (pc : s.pc = site.pc base 16) :
    ∃ st, CountedEmitSteps base s st 2 ∧ st.pc = site.pc base 18 ∧ st.mem = s.mem ∧
      st.readReg64 .x17 = s.readReg64 .x3 + s.readReg64 .x9 ∧
      st.readReg64 .x16 = s.readReg64 .x16 + 1#64 ∧
      st.readReg64 .x5 = s.readReg64 .x5 ∧ st.status = .Running ∧ ReturnContext s st := by
  let addOne : Instr := .addSubImm .W64 .ADD .x16 .x16 1 false
  let addr : Instr := .addSubShift .W64 .ADD .x17 .x3 .x9 .LSL 0
  let count := (s.writeReg64 .x16 (s.readReg64 .x16 + 1#64)).advancePC
  have first := literal_site_step (s := s) (site := site) (i := ⟨16, by decide⟩)
    (inst := addOne) loaded running pc (by decide +kernel)
  have firstEval : (program base).evalInst addOne s = count := by
    change (s.writeReg64 .x16 (evalAddSub .W64 .ADD (s.readReg64 .x16) 1#64 none).1).advancePC = _
    have value (x : Addr) : (evalAddSub .W64 .ADD x 1#64 none).1 = x + 1#64 := by
      simp only [evalAddSub, AddWithCarry64]
      bv_normalize
    rw [value]
  rw [firstEval] at first
  have countPC : count.pc = site.pc base 17 := by
    change s.pc + 4#64 = _
    rw [pc]
    exact site.move_pc base (by decide +kernel)
  let finish := (count.writeReg64 .x17 (s.readReg64 .x3 + s.readReg64 .x9)).advancePC
  have second := literal_site_step (s := count) (site := site) (i := ⟨17, by decide⟩)
    (inst := addr) loaded running countPC (by decide +kernel)
  have secondEval : (program base).evalInst addr count = finish := by
    change (count.writeReg64 .x17 (evalAddSub .W64 .ADD
      (s.readReg64 .x3) (s.readReg64 .x9 <<< 0) none).1).advancePC = _
    have value (x y : Addr) : (evalAddSub .W64 .ADD x (y <<< 0) none).1 = x + y := by
      simp only [evalAddSub, AddWithCarry64]
      bv_normalize
    rw [value]
  rw [secondEval] at second
  have donePC : finish.pc = site.pc base 18 := by
    change count.pc + 4#64 = _
    rw [countPC]
    exact site.move_pc base (by decide +kernel)
  exact ⟨finish, .step first (.step second (.refl _)), donePC, rfl, rfl, rfl, rfl, running, ⟨rfl, rfl, rfl⟩⟩

end Snappy.CompressBlock.ARM64

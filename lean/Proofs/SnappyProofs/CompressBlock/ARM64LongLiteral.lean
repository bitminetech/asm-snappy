import SnappyProofs.CompressBlock.ARM64LiteralSites
import SnappyProofs.CompressBlock.ARM64Permissions
import EthLib.Base.Proofs.ByteOrder
import EthLib.Networking.Snappy.Block

namespace Snappy.CompressBlock.ARM64
open Arm64
open EthLib.Networking.Snappy

private def compareLongWidth : Instr := .addSubImm .W64 .SUBS .xzr .x16 256 false
private def wideLengthBranch : Instr := .bCond .CS 20
private def headerByte : Instr := .str .B8 .x17 (.PostIndex .x5 1)
private def shortLengthByte : Instr := .str .B8 .x16 (.PostIndex .x5 1)
private def longLengthHalf : Instr := .str .H16 .x16 (.PostIndex .x5 2)
private def skipWideLength : Instr := .b 16

/-- The linked long-literal path selects one extra length byte below
256 and two extra length bytes from 256 onward. -/
theorem long_literal_width (site : LiteralSite) {base : Addr} {s : State}
    (loaded : HasImage base s.mem) (running : s.status = .Running) (pc : s.pc = site.pc base 7) :
    ∃ st, CountedEmitSteps base s st 2 ∧ st.mem = s.mem ∧ st.regs = s.regs ∧ st.status = .Running ∧
      st.pc = (if 256 ≤ (s.readReg64 .x16).toNat then site.pc base 13 else site.pc base 9) := by
  let flags := (evalAddSub .W64 .SUBS (s.readReg64 .x16) 256#64 none).2.get!
  let compared := (s.setPState flags).advancePC
  have compare : EmitStep base s compared :=
    literal_site_step (site := site) (i := ⟨7, by decide⟩)
      (inst := compareLongWidth) loaded running pc (by decide +kernel)
  have comparePC : compared.pc = site.pc base 8 := by
    change s.pc + 4#64 = _
    rw [pc]
    exact site.move_pc base (by decide +kernel)
  have carry : flags.c = decide (256 ≤ (s.readReg64 .x16).toNat) :=
    Snappy.ReadLength.ARM64.compare_carry _ 256#64
  let finish := compared.setPC (if 256 ≤ (s.readReg64 .x16).toNat then site.pc base 13 else site.pc base 9)
  have branch := literal_site_step (s := compared) (site := site) (i := ⟨8, by decide⟩)
    (inst := wideLengthBranch) loaded running comparePC (by decide +kernel)
  have eval : (program base).evalInst wideLengthBranch compared = finish := by
    change (if flags.c then compared.setPC (compared.pc + 20#64) else compared.advancePC) = _
    have fall : compared.advancePC = compared.setPC (site.pc base 9) := by
      change compared.setPC (compared.pc + 4#64) = _
      rw [comparePC, site.move_pc base (startIndex := 8) (endIndex := 9) (by decide +kernel)]
    rw [carry, fall, comparePC, site.move_pc base (startIndex := 8) (endIndex := 13) (by decide +kernel)]
    simp [finish]
    split <;> rfl
  rw [eval] at branch
  exact ⟨finish, .step compare (.step branch (.refl _)), rfl, rfl, running, rfl⟩

def longLiteralMem (m : Memory) (out lengthMinusOne : Addr) : Memory :=
  if lengthMinusOne.toNat < 256 then
    (m.write8 out 240).write8 (out + 1) (lengthMinusOne.truncate 8)
  else
    (m.write8 out 244).write16 (out + 1) (lengthMinusOne.truncate 16)

private theorem emitByteStep (site : LiteralSite) {base : Addr} {s : State} {i : Fin 29}
    (loaded : HasImage base s.mem) (running : s.status = .Running) (pc : s.pc = site.pc base i.val)
    (decoded : decode Image.arm64Words[LiteralSite.shortPath.index i] = some headerByte)
    (grant : s.mem.canWrite (s.readReg64 .x5) 1 = true) :
    EmitStep base s
      (((s.setMem (s.mem.write8 (s.readReg64 .x5) ((s.readReg64 .x17).truncate 8))).writeReg64
        .x5 (s.readReg64 .x5 + 1)).advancePC) := by
  have retire := literal_site_step loaded running pc decoded
  have eval : (program base).evalInst headerByte s =
      (((s.setMem (s.mem.write8 (s.readReg64 .x5) ((s.readReg64 .x17).truncate 8))).writeReg64
        .x5 (s.readReg64 .x5 + 1)).advancePC) := by
    simp [Program.evalInst, headerByte, execInstWithSvc, checkAddrSPAligned, checkRegSPAligned,
      AddrMode.baseReg, evalAddrMode, MemWidth.bytes, Reg.x5, grant, Memory.writeSized]
  rw [eval] at retire
  exact retire


private def longTag (wide : Bool) : BitVec 16 := if wide then 244 else 240
private def sizeBytes (wide : Bool) : MemWidth := if wide then .H16 else .B8
private def digitBytes (wide : Bool) : Addr := if wide then 2 else 1
private def tagIndex (wide : Bool) : Fin 29 := ⟨if wide then 13 else 9, by cases wide <;> decide⟩
private def firstStoreIndex (wide : Bool) : Fin 29 := ⟨if wide then 14 else 10, by cases wide <;> decide⟩
private def secondStoreIndex (wide : Bool) : Fin 29 := ⟨if wide then 15 else 11, by cases wide <;> decide⟩

private theorem decode_tag (wide : Bool) :
    decode Image.arm64Words[LiteralSite.shortPath.index (tagIndex wide)] =
      some (.moveWide .W32 .MOVZ .x17 (longTag wide) 0) := by
  cases wide <;> decide +kernel

private theorem decode_store (wide : Bool) :
    decode Image.arm64Words[LiteralSite.shortPath.index (firstStoreIndex wide)] = some headerByte := by
  cases wide <;> decide +kernel

private theorem decode_digit (wide : Bool) :
    decode Image.arm64Words[LiteralSite.shortPath.index (secondStoreIndex wide)] =
      some (.str (sizeBytes wide) .x16 (.PostIndex .x5 (digitBytes wide))) := by
  cases wide <;> decide +kernel

private theorem relative_first_store (wide : Bool) :
    BitVec.ofNat 64 (4 * (tagIndex wide).val) + 4#64 =
      BitVec.ofNat 64 (4 * (firstStoreIndex wide).val) := by
  cases wide <;> decide +kernel

private theorem relative_second_store (wide : Bool) :
    BitVec.ofNat 64 (4 * (firstStoreIndex wide).val) + 4#64 =
      BitVec.ofNat 64 (4 * (secondStoreIndex wide).val) := by
  cases wide <;> decide +kernel

private theorem emitLengthStep (site : LiteralSite) (wide : Bool) {base : Addr} {s : State}
    (loaded : HasImage base s.mem) (running : s.status = .Running)
    (pc : s.pc = site.pc base (secondStoreIndex wide).val)
    (grant : s.mem.canWrite (s.readReg64 .x5) (sizeBytes wide).bytes = true) :
    EmitStep base s
      (((s.setMem (s.mem.writeSized (sizeBytes wide) (s.readReg64 .x5) (s.readReg64 .x16))).writeReg64
        .x5 (s.readReg64 .x5 + digitBytes wide)).advancePC) := by
  have retire := literal_site_step loaded running pc (decode_digit wide)
  have eval : (program base).evalInst (.str (sizeBytes wide) .x16 (.PostIndex .x5 (digitBytes wide))) s =
      (((s.setMem (s.mem.writeSized (sizeBytes wide) (s.readReg64 .x5) (s.readReg64 .x16))).writeReg64
        .x5 (s.readReg64 .x5 + digitBytes wide)).advancePC) := by
    change (if !s.mem.canWrite (s.readReg64 .x5) (sizeBytes wide).bytes then
      s.setStatus (.Exception "permission fault") else _) = _
    rw [grant]
    rfl
  rw [eval] at retire
  exact retire

/-- The two long literal formats write their tag and one or two
little-endian length bytes and advance to payload setup. -/
theorem long_literal_stores (site : LiteralSite) (wide : Bool) {base : Addr} {s : State}
    (loaded : HasImage base s.mem) (running : s.status = .Running)
    (pc : s.pc = site.pc base (tagIndex wide).val)
    (mode : wide = decide (256 ≤ (s.readReg64 .x16).toNat))
    (tagWrite : s.mem.canWrite (s.readReg64 .x5) 1 = true)
    (lengthWrite : s.mem.canWrite (s.readReg64 .x5 + 1) (sizeBytes wide).bytes = true)
    (tagOutside : OutsideCode base (s.readReg64 .x5))
    (lowOutside : OutsideCode base (s.readReg64 .x5 + 1)) :
    ∃ st, EmitWithin base s st 4 ∧ st.pc = site.pc base 16 ∧ st.status = .Running ∧
      st.mem = longLiteralMem s.mem (s.readReg64 .x5) (s.readReg64 .x16) ∧
      st.readReg64 .x5 = s.readReg64 .x5 + 1 + digitBytes wide ∧
      st.readReg64 .x16 = s.readReg64 .x16 ∧ st.readReg64 .x9 = s.readReg64 .x9 ∧
      st.readReg64 .x3 = s.readReg64 .x3 := by
  let tag := (longTag wide).zeroExtend 64
  let marked := (s.writeReg .W32 .x17 tag).advancePC
  have make := literal_site_step loaded running pc (decode_tag wide)
  have evalTag : (program base).evalInst (.moveWide .W32 .MOVZ .x17 (longTag wide) 0) s = marked := by
    change (s.writeReg .W32 .x17 (tag <<< 0)).advancePC = _
    rw [BitVec.shiftLeft_zero]
  rw [evalTag] at make
  have markedPC : marked.pc = site.pc base (firstStoreIndex wide).val := by
    change s.pc + 4#64 = _
    rw [pc]
    exact site.move_pc base (relative_first_store wide)
  let taggedMem := s.mem.write8 (s.readReg64 .x5) (tag.truncate 8)
  let tagged := ((marked.setMem taggedMem).writeReg64 .x5 (s.readReg64 .x5 + 1)).advancePC
  have tagValue : (marked.readReg64 .x17).truncate 8 = tag.truncate 8 := by
    cases wide <;> rfl
  have emit := emitByteStep site (s := marked) loaded running markedPC (decode_store wide) tagWrite
  change EmitStep base marked
    (((marked.setMem (s.mem.write8 (s.readReg64 .x5) ((marked.readReg64 .x17).truncate 8))).writeReg64
      .x5 (s.readReg64 .x5 + 1)).advancePC) at emit
  rw [tagValue] at emit
  have taggedPC : tagged.pc = site.pc base (secondStoreIndex wide).val := by
    change marked.pc + 4#64 = _
    rw [markedPC]
    exact site.move_pc base (relative_second_store wide)
  have taggedImage : HasImage base tagged.mem := write_byte_preserves_image loaded tagOutside
  have taggedWrite : tagged.mem.canWrite (tagged.readReg64 .x5) (sizeBytes wide).bytes = true :=
    (SnappyProofs.ARM64Memory.allPerm_eq
      (fun a => SnappyProofs.ARM64Memory.write8_perm s.mem (s.readReg64 .x5) a _) _ _ _).trans lengthWrite
  let written := ((tagged.setMem (taggedMem.writeSized (sizeBytes wide) (s.readReg64 .x5 + 1)
    (s.readReg64 .x16))).writeReg64 .x5 (s.readReg64 .x5 + 1 + digitBytes wide)).advancePC
  have digit : EmitStep base tagged written :=
    emitLengthStep site wide taggedImage running taggedPC taggedWrite
  have memory : written.mem = longLiteralMem s.mem (s.readReg64 .x5) (s.readReg64 .x16) := by
    unfold longLiteralMem
    cases wide
    · have narrow : (s.readReg64 .x16).toNat < 256 :=
        Nat.lt_of_not_ge (decide_eq_false_iff_not.mp mode.symm)
      rw [ite_eq_left narrow]
      rfl
    · have wideEnough : 256 ≤ (s.readReg64 .x16).toNat := of_decide_eq_true mode.symm
      rw [ite_eq_right (Nat.not_lt_of_ge wideEnough)]
      rfl
  cases wide with
  | true =>
    have donePC : written.pc = site.pc base 16 := by
      change tagged.pc + 4#64 = _
      rw [taggedPC]
      exact site.move_pc base (by decide +kernel)
    exact ⟨written, ⟨3, .step make (.step emit (.step digit (.refl _))), by decide⟩, donePC, running,
      memory, rfl, rfl, rfl, rfl⟩
  | false =>
    have wrotePC : written.pc = site.pc base 12 := by
      change tagged.pc + 4#64 = _
      rw [taggedPC]
      exact site.move_pc base (by decide +kernel)
    have wroteImage : HasImage base written.mem :=
      write_byte_preserves_image taggedImage lowOutside
    let final := written.setPC (site.pc base 16)
    have jump := literal_site_step (site := site) (i := ⟨12, by decide⟩) (s := written)
      (inst := skipWideLength) wroteImage running wrotePC (by decide +kernel)
    have evaluation : (program base).evalInst skipWideLength written = final := by
      change written.setPC (written.pc + 16#64) = written.setPC (site.pc base 16)
      rw [wrotePC, site.move_pc base (startIndex := 12) (endIndex := 16) (by decide +kernel)]
    rw [evaluation] at jump
    exact ⟨final, ⟨4, .step make (.step emit (.step digit (.step jump (.refl _)))), by decide⟩, rfl, running,
      memory, rfl, rfl, rfl, rfl⟩


/-- The pinned format uses the same one- and two-digit long headers on
every length supported by the assembly block compressor. -/
theorem long_literal_header (lengthMinusOne : Nat) (long : 60 ≤ lengthMinusOne)
    (fits : lengthMinusOne < 65536) :
    literalHeader (lengthMinusOne + 1) =
      if lengthMinusOne < 256 then [240, UInt8.ofNat lengthMinusOne]
      else [244, UInt8.ofNat lengthMinusOne, UInt8.ofNat (lengthMinusOne / 256)] := by
  unfold literalHeader
  rw [show lengthMinusOne + 1 - 1 = lengthMinusOne by omega, ite_eq_right (Nat.not_lt_of_ge long)]
  by_cases narrow : lengthMinusOne < 256
  · have width : literalLengthBytes lengthMinusOne = 1 := by
      unfold literalLengthBytes
      exact ite_eq_left narrow
    rw [width, ite_eq_left narrow]
    change UInt8.ofNat ((59 + 1) * 4) ::
      (EthLib.Base.ByteOrder.toLE (0 + 1) lengthMinusOne).toList = _
    rw [EthLib.Base.ByteOrder.toList_toLE_succ]
    rfl
  · have width : literalLengthBytes lengthMinusOne = 2 := by
      unfold literalLengthBytes
      rw [ite_eq_right narrow, ite_eq_left fits]
    rw [width, ite_eq_right narrow]
    change UInt8.ofNat ((59 + 2) * 4) ::
      (EthLib.Base.ByteOrder.toLE (1 + 1) lengthMinusOne).toList = _
    rw [EthLib.Base.ByteOrder.toList_toLE_succ]
    rfl

end Snappy.CompressBlock.ARM64

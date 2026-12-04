import SnappyProofs.UncompressBlock.ARM64Silent
import SnappyProofs.UncompressBlock.ARM64Replay
import SnappyProofs.UncompressBlock.ARM64Arithmetic
import EthLib.Base.Proofs.ByteOrder

namespace Snappy.UncompressBlock.ARM64

open Arm64

private def copyOneInstructions : List Instr :=
  [.bitfield .W64 .UBFM (.gpr 9) (.gpr 7) 2 4,
   .addSubImm .W64 .ADD (.gpr 9) (.gpr 9) 4 false,
   .bitfield .W64 .UBFM (.gpr 10) (.gpr 7) 5 63,
   .ldr .W32 .B8 false (.gpr 11) (.PostIndex (.gpr 2) 1),
   .logicalShift .W64 .ORR (.gpr 10) (.gpr 11) (.gpr 10) .LSL 8,
   .b 52]

private theorem copy_one_decode :
    ∀ index : Fin 6, decoded (50 + index.val) = some copyOneInstructions[index.val]! := by
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3000000 in
set_option linter.unusedSimpArgs false in
private theorem copy_one_pc (base : Address) (state : State) (index : Nat)
    (inside : index < 6) (pc : state.pc = base + 200#64)
    (readable : state.mem.canRead (state.regs.regs 2#5) 1 = true) :
    let after := evaluatePrefix base copyOneInstructions state index
    after.pc = base + BitVec.ofNat 64 (4 * (50 + index)) ∧ after.mem = state.mem ∧
      after.status = state.status := by
  have casesIndex : index = 0 ∨ index = 1 ∨ index = 2 ∨ index = 3 ∨ index = 4 ∨ index = 5 := by omega
  rcases casesIndex with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [evaluatePrefix, copyOneInstructions, Program.evalInst, execInstWithSvc, State.advancePC,
      State.readReg64, State.readReg, State.writeReg, State.writeReg64, State.setStatus,
      evalAddrMode, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg,
      RegFile.read, RegFile.write, readable, pc, BitVec.add_assoc, evalAddSub,
      evalLogical, evalBitfield, State.setPState, shiftVal, shift64]

def copyOneLengthBits (state : State) : Address := ((state.regs.regs 7#5 >>> 2) &&& 7) + 4
def copyOneOffsetBits (state : State) : Address :=
  (state.mem.read8 (state.regs.regs 2#5)).zeroExtend 64 ||| ((state.regs.regs 7#5 >>> 5) <<< 8)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3000000 in
set_option linter.unusedSimpArgs false in
private theorem copy_one_effect (base : Address) (state : State)
    (pc : state.pc = base + 200#64) (readable : state.mem.canRead (state.regs.regs 2#5) 1 = true) :
    let after := evaluatePrefix base copyOneInstructions state 6
    after.pc = base + 272#64 ∧ after.regs.regs 2#5 = state.regs.regs 2#5 + 1#64 ∧
      after.regs.regs 9#5 = copyOneLengthBits state ∧ after.regs.regs 10#5 = copyOneOffsetBits state ∧
      after.mem = state.mem ∧ after.status = state.status := by
  have sameOp : (BitfieldOp.UBFM == BitfieldOp.UBFM) = true := by decide
  simp [evaluatePrefix, copyOneInstructions, Program.evalInst, execInstWithSvc, State.advancePC,
    State.setPC, State.readReg64, State.readReg, State.writeReg, State.writeReg64, State.setStatus,
    evalAddrMode, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, evalBitfield, evalLogical,
    evalAddSub, add_word, shiftVal, shift64, copyOneLengthBits, copyOneOffsetBits, sameOp,
    RegFile.read, RegFile.write, Memory.readSized, readable, pc, BitVec.add_assoc]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3000000 in
set_option linter.unusedSimpArgs false in
private theorem copy_one_keeps_register (base : Address) (state : State) (index : BitVec 5)
    (pc : state.pc = base + 200#64) (readable : state.mem.canRead (state.regs.regs 2#5) 1 = true)
    (source : index ≠ 2#5) (len : index ≠ 9#5) (offset : index ≠ 10#5) (byte : index ≠ 11#5) :
    (evaluatePrefix base copyOneInstructions state 6).regs.regs index = state.regs.regs index := by
  simp [evaluatePrefix, copyOneInstructions, Program.evalInst, execInstWithSvc, State.advancePC,
    State.setPC, State.readReg64, State.readReg, State.writeReg, State.writeReg64, State.setStatus,
    evalAddrMode, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, evalLogical,
    evalAddSub, RegFile.read, RegFile.write, readable, pc, BitVec.add_assoc, source, len, offset, byte]

/-- Decode the inline three copy-length bits and the offset split between the
tag and its following byte. Only that following byte is fetched from input. -/
theorem replay_copy_one_field {base : Address} {state : State}
    (running : state.status = .Running) (loaded : ImageLoaded base state.mem)
    (pc : state.pc = base + 200#64) (readable : state.mem.canRead (state.regs.regs 2#5) 1 = true) :
    ∃ after trace, MetadataRun base 6 trace
      [(state.mem.read8 (state.regs.regs 2#5)).zeroExtend 64] state after ∧ after.pc = base + 272#64 ∧
      after.regs.regs 2#5 = state.regs.regs 2#5 + 1#64 ∧
      after.regs.regs 9#5 = copyOneLengthBits state ∧ after.regs.regs 10#5 = copyOneOffsetBits state ∧
      after.mem = state.mem ∧ after.status = .Running ∧
      (∀ index : BitVec 5, index ≠ 2#5 → index ≠ 9#5 → index ≠ 10#5 → index ≠ 11#5 →
        after.regs.regs index = state.regs.regs index) := by
  have each (index : Nat) (inside : index < copyOneInstructions.length) :
      decoded (50 + index) = some copyOneInstructions[index]! :=
    copy_one_decode ⟨index, inside⟩
  obtain ⟨trace, path⟩ := replay_fixed_metadata 6 (by decide) each (by decide) (by
    intro index inside
    obtain ⟨pos, mem, live⟩ := copy_one_pc base state index inside pc readable
    exact ⟨live.trans running, mem.symm ▸ loaded, pos⟩)
  have feed : prefixWords base 50 copyOneInstructions state 6 =
      [(state.mem.read8 (state.regs.regs 2#5)).zeroExtend 64] := by
    simp [prefixWords, copyOneInstructions, publicWords, payloadLoad, evaluatePrefix, Program.evalInst,
      execInstWithSvc, evalAddrMode, Memory.readSized, State.advancePC, State.readReg64, State.writeReg,
      State.writeReg64, RegFile.read, RegFile.write, evalAddSub]
  rw [feed] at path
  obtain ⟨target, cursor, length, offset, memory, live⟩ := copy_one_effect base state pc readable
  exact ⟨_, trace, path, target, cursor, length, offset, memory, live.trans running,
    fun index => copy_one_keeps_register base state index pc readable⟩


inductive CopyOffsetWidth where
  | two | four

def CopyOffsetWidth.index : CopyOffsetWidth → Nat
  | .two => 63
  | .four => 67

def CopyOffsetWidth.size : CopyOffsetWidth → MemWidth
  | .two => .H16
  | .four => .W32

def CopyOffsetWidth.load (width : CopyOffsetWidth) : Instr :=
  .ldr .W32 width.size false (.gpr 10) (.PostIndex (.gpr 2) (BitVec.ofNat 64 width.size.bytes))

private theorem wide_copy_decode : ∀ width : CopyOffsetWidth,
    decoded width.index = some width.load := by
  intro width
  cases width <;> decide +kernel

private theorem wide_copy_jump : decoded 64 = some (.b 16) := by
  decide +kernel

def CopyOffsetWidth.loaded (width : CopyOffsetWidth) (state : State) : State :=
  { state with
    regs := (state.regs.write 2 (state.regs.regs 2#5 + BitVec.ofNat 64 width.size.bytes)).write 10
      (state.mem.readSized width.size false (state.regs.regs 2#5))
    pc := state.pc + 4 }

def CopyOffsetWidth.after (width : CopyOffsetWidth) (base : Address) (state : State) : State :=
  { width.loaded state with pc := base + 272#64 }

set_option linter.unusedSimpArgs false in
private theorem wide_copy_effect (width : CopyOffsetWidth) (base : Address) (state : State)
    (readable : state.mem.canRead (state.regs.regs 2#5) width.size.bytes = true) :
    (program base).evalInst width.load state = width.loaded state := by
  cases width <;>
    simp only [CopyOffsetWidth.size, MemWidth.bytes] at readable <;>
    simp [Program.evalInst, execInstWithSvc, CopyOffsetWidth.load, CopyOffsetWidth.loaded,
      CopyOffsetWidth.size, State.advancePC, State.readReg, State.readReg64, State.writeReg,
      State.writeReg64, State.setStatus, evalAddrMode, checkAddrSPAligned, checkRegSPAligned,
      AddrMode.baseReg, RegFile.read, RegFile.write, Memory.readSized, readable]

/-- The two- and four-byte offset forms perform a single little-endian
load and advance by its exact width before reaching the offset guards. -/
theorem replay_copy_wide_field {base : Address} {state : State} (width : CopyOffsetWidth)
    (running : state.status = .Running) (loaded : ImageLoaded base state.mem)
    (pc : state.pc = base + BitVec.ofNat 64 (4 * width.index))
    (readable : state.mem.canRead (state.regs.regs 2#5) width.size.bytes = true) :
    ∃ steps trace, MetadataRun base steps trace
      [state.mem.readSized width.size false (state.regs.regs 2#5)] state (width.after base state) ∧ steps ≤ 2 := by
  have inside : width.index < 95 := by cases width <;> decide
  have readPath := MetadataRun.single inside (wide_copy_decode width) running loaded pc
  have feed : publicWords width.index state width.load = [state.mem.readSized width.size false (state.regs.regs 2#5)] := by
    cases width <;> rfl
  rw [feed] at readPath
  rw [wide_copy_effect width base state readable] at readPath
  cases width with
  | four =>
    have coincide : CopyOffsetWidth.four.loaded state = CopyOffsetWidth.four.after base state := by
      simp [CopyOffsetWidth.loaded, CopyOffsetWidth.after, CopyOffsetWidth.index, pc, BitVec.add_assoc]
    rw [coincide] at readPath
    exact ⟨1, _, readPath, by decide⟩
  | two =>
    let next := CopyOffsetWidth.two.loaded state
    have nextRunning : next.status = .Running := running
    have nextLoaded : ImageLoaded base next.mem := loaded
    have nextPC : next.pc = base + 256#64 := by
      change state.pc + 4#64 = _
      simp [pc, CopyOffsetWidth.index, BitVec.add_assoc]
    have jump := MetadataRun.singleSilent (by decide : 64 < 95) wide_copy_jump nextRunning nextLoaded nextPC (by decide)
    have endpoint : (program base).evalInst (.b 16) next = CopyOffsetWidth.two.after base state := by
      simp [Program.evalInst, execInstWithSvc, State.setPC, nextPC, CopyOffsetWidth.after, next,
        BitVec.add_assoc]
    rw [endpoint] at jump
    exact ⟨2, _, readPath.append jump, by decide⟩


theorem copy_one_length_nat (state : State) (tag : BitVec 8)
    (tagWord : state.regs.regs 7#5 = tag.zeroExtend 64) :
    (copyOneLengthBits state).toNat = 4 + (tag.toNat / 4) % 8 := by
  rw [copyOneLengthBits, tagWord]
  simp only [BitVec.toNat_add, BitVec.toNat_and, BitVec.toNat_ushiftRight,
    BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth_of_le (by decide : 8 ≤ 64),
    Nat.shiftRight_eq_div_pow]
  change ((tag.toNat / 4 &&& 7) + 4) % 2 ^ 64 = _
  rw [show tag.toNat / 4 &&& 7 = tag.toNat / 4 % 8 from Nat.and_two_pow_sub_one_eq_mod _ 3,
    Nat.mod_eq_of_lt (by omega)]
  omega

theorem copy_one_offset_nat (state : State) (tag : BitVec 8)
    (tagWord : state.regs.regs 7#5 = tag.zeroExtend 64) :
    (copyOneOffsetBits state).toNat =
      (tag.toNat / 32) * 256 + (state.mem.read8 (state.regs.regs 2#5)).toNat := by
  let low := state.mem.read8 (state.regs.regs 2#5)
  let high := state.regs.regs 7#5 >>> 5
  have highNat : high.toNat = tag.toNat / 32 := by
    have small := tag.isLt
    have fits : tag.toNat < 2 ^ 64 := by omega
    simp [high, tagWord, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt fits]
  have packed : copyOneOffsetBits state = (high ++ low).setWidth 64 := by
    rw [BitVec.setWidth_append_eq_shiftLeft_setWidth_or, BitVec.or_comm]
    simp [copyOneOffsetBits, high, low]
  rw [packed, BitVec.toNat_setWidth, BitVec.toNat_append_eq_mul_add, highNat]
  have tagSmall := tag.isLt
  have lowSmall := low.isLt
  change ((tag.toNat / 32) * 256 + low.toNat) % 2 ^ 64 =
    (tag.toNat / 32) * 256 + low.toNat
  exact Nat.mod_eq_of_lt (by omega)

def CopyOffsetWidth.fieldBytes (width : CopyOffsetWidth) (state : State) : List UInt8 :=
  (List.range width.size.bytes).map fun index =>
    UInt8.ofBitVec (state.mem.read8 (state.regs.regs 2#5 + BitVec.ofNat 64 index))

/-- The value loaded by either wide offset form agrees with the pinned
little-endian reader on exactly the same input bytes. -/
theorem wide_copy_offset_nat (width : CopyOffsetWidth) (state : State) (base : Address) :
    ((width.after base state).regs.regs 10#5).toNat =
      EthLib.Base.ByteOrder.ofLE (width.fieldBytes state).toArray.toVector := by
  rw [EthLib.Base.ByteOrder.ofLE_toVector]
  let address := state.regs.regs 2#5
  cases width
  · change ((state.mem.read16 address).setWidth 64).toNat = _
    rw [BitVec.toNat_setWidth_of_le (by decide : 16 ≤ 64)]
    unfold Memory.read16
    rw [BitVec.toNat_append_eq_mul_add]
    change (state.mem.read8 (address + 1#64)).toNat * 256 + (state.mem.read8 (address + 0#64)).toNat =
      (state.mem.read8 (address + 0#64)).toNat + 256 * (state.mem.read8 (address + 1#64)).toNat
    omega
  · change ((state.mem.read32 address).setWidth 64).toNat = _
    rw [BitVec.toNat_setWidth_of_le (by decide : 32 ≤ 64)]
    unfold Memory.read32
    repeat' rw [BitVec.toNat_append_eq_mul_add]
    change (((state.mem.read8 (address + 3#64)).toNat * 256 +
        (state.mem.read8 (address + 2#64)).toNat) * 256 +
      (state.mem.read8 (address + 1#64)).toNat) * 256 + (state.mem.read8 (address + 0#64)).toNat = _
    change _ = (state.mem.read8 (address + 0#64)).toNat + 256 *
      ((state.mem.read8 (address + 1#64)).toNat + 256 *
        ((state.mem.read8 (address + 2#64)).toNat + 256 * (state.mem.read8 (address + 3#64)).toNat))
    omega

end Snappy.UncompressBlock.ARM64

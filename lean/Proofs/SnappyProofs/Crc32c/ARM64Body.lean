import SnappyProofs.Crc32c.ARM64Scalar
import SnappyProofs.Crc32c.Table
import SnappyProofs.Crc32c.ARM64Trace

namespace Snappy.Crc32c.ARM64

open Arm64
open SnappyProofs.Crc32c (linkedTableStep)

def payloadByte (s : State) : UInt8 := UInt8.ofBitVec (s.mem.read8 (s.readReg64 .x2))

private def decodedIndex (s : State) : Fin 256 :=
  let byte := (payloadByte s).toBitVec.setWidth 32
  let index := (s.readReg32 .x5 ^^^ byte).setWidth 8
  ⟨index.toNat, index.isLt⟩

def lookupState (s : State) : State := tableIndex (mixByte (takeByte s))

def runBody (base : BitVec 64) (s : State) : State :=
   (updateCRC (lookupWord (decodedIndex s) (lookupState s))).setPC (base + 16#64)

theorem lookup_state_table (s : State) :
    (lookupState s).readReg64 .x4 = s.readReg64 .x4 := by
  rfl

theorem lookup_state_index (s : State) :
    (lookupState s).readReg64 .x6 = BitVec.ofNat 64 (decodedIndex s).val := by
  simp [lookupState, tableIndex, mixByte, takeByte, decodedIndex, payloadByte,
    State.advancePC, State.readReg32, State.writeReg32, State.readReg64,
    State.writeReg64, RegFile.read, RegFile.write,
    BitVec.truncate_eq_setWidth]
  rw [BitVec.xor_comm]
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_setWidth_of_le (by decide : 8 ≤ 64), BitVec.toNat_setWidth]
  omega

theorem body_result (base : BitVec 64) (s : State) :
    (runBody base s).readReg32 .x5 = linkedTableStep (s.readReg32 .x5) (payloadByte s) := by
  simp [runBody, updateCRC, lookupWord, lookupState, tableIndex, mixByte, takeByte,
    linkedTableStep, decodedIndex, State.advancePC, State.setPC,
    State.readReg32, State.writeReg32, State.readReg64, State.writeReg64,
    RegFile.read, RegFile.write, BitVec.truncate_eq_setWidth]
  rw [← BitVec.setWidth_ushiftRight (by decide : 32 ≤ 64),
    BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64), BitVec.setWidth_eq]
  exact BitVec.xor_comm _ _

theorem body_advance (base : BitVec 64) (s : State) :
    (runBody base s).readReg64 .x2 = s.readReg64 .x2 + 1#64 :=
  rfl

theorem body_table (base : BitVec 64) (s : State) :
    (runBody base s).readReg64 .x4 = s.readReg64 .x4 :=
  rfl

theorem body_end (base : BitVec 64) (s : State) :
    (runBody base s).readReg64 .x3 = s.readReg64 .x3 :=
  rfl

private theorem advance_4 {current base : BitVec 64} (offset : Nat)
    (atSite : current = base + BitVec.ofNat 64 offset) :
    current + 4#64 = base + BitVec.ofNat 64 (offset + 4) := by
  rw [atSite, BitVec.add_assoc]
  congr 1
  exact BitVec.ofNat_add_ofNat offset 4

def bodyTrace (base : Addr) (s : State) : List Event :=
  let taken := takeByte s
  let mixed := mixByte taken
  let indexed := lookupState s
  let loaded := lookupWord (decodedIndex s) indexed
  let updated := updateCRC loaded
  [observed base s, observed base taken, observed base mixed, observed base indexed,
    observed base loaded, observed base updated]

theorem body_steps {base : BitVec 64} {s : State}
    (loaded : ImageLoaded base s.mem) (running : s.status = .Running)
    (pc : s.pc = base + 24#64)
    (table : s.readReg64 .x4 = base + BitVec.ofNat 64 tableOffset)
    (readable : s.mem.canRead (s.readReg64 .x2) 1 = true) :
    Prefix base (bodyTrace base s) s (runBody base s) := by
  have p7 : (takeByte s).pc = base + 28#64 := advance_4 24 pc
  have p8 : (mixByte (takeByte s)).pc = base + 32#64 := advance_4 28 p7
  have p9 : (lookupState s).pc = base + 36#64 := advance_4 32 p8
  have p10 : (lookupWord (decodedIndex s) (lookupState s)).pc = base + 40#64 := advance_4 36 p9
  have p11 : (updateCRC (lookupWord (decodedIndex s) (lookupState s))).pc =
      base + 44#64 := advance_4 40 p10
  have l6 := load_byte loaded running pc readable
  have l7 := mix_byte (s := takeByte s) loaded running p7
  have l8 := mask_byte (s := mixByte (takeByte s)) loaded running p8
  have l9 := lookup_word (s := lookupState s) (decodedIndex s) loaded running p9
    ((lookup_state_table s).trans table) (lookup_state_index s)
  have l10 := update_crc (s := lookupWord (decodedIndex s) (lookupState s)) loaded running p10
  have l11 := loop_back (s := updateCRC (lookupWord (decodedIndex s) (lookupState s))) loaded running p11
  exact .next (beforeReturn pc (by decide)) l6
    (.next (beforeReturn p7 (by decide)) l7
    (.next (beforeReturn p8 (by decide)) l8
    (.next (beforeReturn p9 (by decide)) l9
    (.next (beforeReturn p10 (by decide)) l10
    (.next (beforeReturn p11 (by decide)) l11 (.refl _))))))


def lookupIndex (word : BitVec 32) (byte : UInt8) : BitVec 8 :=
  (word ^^^ byte.toBitVec.setWidth 32).setWidth 8

def bodyEvents (base sp start : Addr) (index : BitVec 8) : List Event :=
  [site base 24 sp [⟨start, 1⟩], site base 28 sp, site base 32 sp,
   site base 36 sp [⟨base + BitVec.ofNat 64 tableOffset +
     (index.setWidth 64 <<< 2), 4⟩], site base 40 sp, site base 44 sp]

theorem body_trace {base : Addr} {s : State}
    (pc : s.pc = base + 24#64)
    (table : s.readReg64 .x4 = base + BitVec.ofNat 64 tableOffset) :
    bodyTrace base s = bodyEvents base s.sp (s.readReg64 .x2)
      (lookupIndex (s.readReg32 .x5) (payloadByte s)) := by
  have p7 : (takeByte s).pc = base + 28#64 := advance_4 24 pc
  have p8 : (mixByte (takeByte s)).pc = base + 32#64 := advance_4 28 p7
  have p9 : (lookupState s).pc = base + 36#64 := advance_4 32 p8
  have p10 : (lookupWord (decodedIndex s) (lookupState s)).pc = base + 40#64 := advance_4 36 p9
  have p11 : (updateCRC (lookupWord (decodedIndex s) (lookupState s))).pc =
      base + 44#64 := advance_4 40 p10
  have index : (lookupState s).readReg64 .x6 =
      (lookupIndex (s.readReg32 .x5) (payloadByte s)).setWidth 64 := by
    rw [lookup_state_index]
    let result := lookupIndex (s.readReg32 .x5) (payloadByte s)
    change BitVec.ofNat 64 result.toNat = result.setWidth 64
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat, BitVec.toNat_setWidth_of_le (by decide : 8 ≤ 64)]
    exact Nat.mod_eq_of_lt (Nat.lt_trans result.isLt (by decide))
  change [observed base s, observed base (takeByte s), observed base (mixByte (takeByte s)),
    observed base (lookupState s), observed base (lookupWord (decodedIndex s) (lookupState s)),
    observed base (updateCRC (lookupWord (decodedIndex s) (lookupState s)))] = _
  unfold bodyEvents
  rw [observed_at pc, observed_at p7, observed_at p8, observed_at p9, observed_at p10,
    observed_at p11, lookup_state_table, table, index]
  rfl

end Snappy.Crc32c.ARM64

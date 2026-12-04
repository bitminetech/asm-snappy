import SnappyProofs.Crc32c.ARM64Run
import SnappyProofs.ReadLength.ARM64Prefix

namespace Snappy.Crc32c.ARM64

open Arm64

def mixByte (s : State) : State :=
  (s.writeReg32 .x6 (s.readReg32 .x6 ^^^ s.readReg32 .x5)).advancePC

theorem mix_byte {base : BitVec 64} {s : State}
    (loaded : ImageLoaded base s.mem) (running : s.status = .Running)
    (pc : s.pc = base + 28#64) :
    Step (program base) s (mixByte s) := by
  have step := stepAt (index := ⟨7, by decide⟩) loaded running pc
  have eval : (program base).evalInst instructions[7]! s = mixByte s := by
    let a := s.readReg32 .x6
    let b := s.readReg32 .x5
    change (s.writeReg32 .x6
      ((((a.setWidth 64 ^^^ (((b.setWidth 64).setWidth 32) <<< 0).setWidth 64).setWidth 32).setWidth 64).setWidth 32)).advancePC = _
    simp only [mixByte, BitVec.shiftLeft_zero, BitVec.setWidth_xor,
      BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64), BitVec.setWidth_eq]
    rfl
  exact eval ▸ step

def tableIndex (s : State) : State :=
  (s.writeReg32 .x6 ((s.readReg32 .x6).setWidth 8 |>.setWidth 32)).advancePC

theorem mask_byte {base : BitVec 64} {s : State}
    (loaded : ImageLoaded base s.mem) (running : s.status = .Running)
    (pc : s.pc = base + 32#64) :
    Step (program base) s (tableIndex s) := by
  have step := stepAt (index := ⟨8, by decide⟩) loaded running pc
  have eval : (program base).evalInst instructions[8]! s = tableIndex s := by
    let a := s.readReg32 .x6
    change (s.writeReg32 .x6
      ((((a.setWidth 64 &&& 0x000000ff000000ff#64).setWidth 32).setWidth 64).setWidth 32)).advancePC = _
    simp only [tableIndex, BitVec.setWidth_and,
      BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64), BitVec.setWidth_eq]
    exact congrArg (fun w => (s.writeReg32 .x6 w).advancePC) (mask_index a)
  exact eval ▸ step

def updateCRC (s : State) : State :=
  (s.writeReg32 .x5 ((s.readReg32 .x6) ^^^ ((s.readReg32 .x5) >>> 8))).advancePC

theorem update_crc {base : BitVec 64} {s : State}
    (loaded : ImageLoaded base s.mem) (running : s.status = .Running)
    (pc : s.pc = base + 40#64) :
    Step (program base) s (updateCRC s) := by
  have step := stepAt (index := ⟨10, by decide⟩) loaded running pc
  have eval : (program base).evalInst instructions[10]! s = updateCRC s := by
    let a := s.readReg32 .x6
    let b := s.readReg32 .x5
    change (s.writeReg32 .x5
      ((((a.setWidth 64 ^^^ (((b.setWidth 64).setWidth 32) >>> 8).setWidth 64).setWidth 32).setWidth 64).setWidth 32)).advancePC = _
    simp only [updateCRC, BitVec.setWidth_xor,
      BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64), BitVec.setWidth_eq]
    rfl
  exact eval ▸ step

theorem loop_back {base : BitVec 64} {s : State}
    (loaded : ImageLoaded base s.mem) (running : s.status = .Running)
    (pc : s.pc = base + 44#64) :
    Step (program base) s (s.setPC (base + 16#64)) := by
  have step := stepAt (index := ⟨11, by decide⟩) loaded running pc
  have eval : (program base).evalInst instructions[11]! s = s.setPC (base + 16#64) := by
    change s.setPC (s.pc + (-28#64)) = _
    rw [pc, BitVec.add_assoc]
    rfl
  exact eval ▸ step

def compareCursor (s : State) : State :=
  (s.setPState (evalAddSub .W64 .SUBS (s.readReg64 .x2) (s.readReg64 .x3) none).2.get!).advancePC

theorem compare_cursor {base : BitVec 64} {s : State}
    (loaded : ImageLoaded base s.mem) (running : s.status = .Running)
    (pc : s.pc = base + 16#64) :
    Step (program base) s (compareCursor s) := by
  have step := stepAt (index := ⟨4, by decide⟩) loaded running pc
  have eval : (program base).evalInst instructions[4]! s = compareCursor s := by
    change (s.setPState (evalAddSub .W64 .SUBS (s.readReg64 .x2)
      (s.readReg64 .x3 <<< 0) none).2.get!).advancePC = _
    rw [BitVec.shiftLeft_zero]
    rfl
  exact eval ▸ step

def loopTest (base : BitVec 64) (s : State) : State :=
  s.setPC (base + if s.pstate.c then 48#64 else 24#64)

theorem branch_on_carry {base : BitVec 64} {s : State}
    (loaded : ImageLoaded base s.mem) (running : s.status = .Running)
    (pc : s.pc = base + 20#64) :
    Step (program base) s (loopTest base s) := by
  have step := stepAt (index := ⟨5, by decide⟩) loaded running pc
  have eval : (program base).evalInst instructions[5]! s = loopTest base s := by
    change (if s.pstate.c then s.setPC (s.pc + 28#64) else s.advancePC) = _
    unfold loopTest
    rw [pc]
    split <;> simp only [State.advancePC, State.setPC, pc, BitVec.add_assoc] <;> rfl
  exact eval ▸ step

theorem carry_at_compare (s : State) :
    (compareCursor s).pstate.c =
      decide ((s.readReg64 .x3).toNat ≤ (s.readReg64 .x2).toNat) :=
  Snappy.ReadLength.ARM64.compare_carry _ _

end Snappy.Crc32c.ARM64

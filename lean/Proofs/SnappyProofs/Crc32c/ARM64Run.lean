import SnappyProofs.Crc32c.ARM64Image

namespace Snappy.Crc32c.ARM64

open Arm64

def loadSpan (s : State) : State :=
  ((s.writeReg64 .x2 (s.mem.read64 (s.readReg64 .x0))).writeReg64
    .x3 (s.mem.read64 (s.readReg64 .x0 + 8#64))).advancePC

theorem load_span {base : BitVec 64} {s : State}
    (loaded : ImageLoaded base s.mem) (running : s.status = .Running)
    (pc : s.pc = base)
    (first : s.mem.canRead (s.readReg64 .x0) 8 = true)
    (second : s.mem.canRead (s.readReg64 .x0 + 8#64) 8 = true) :
    Step (program base) s (loadSpan s) := by
  have step := stepAt (index := ⟨0, by decide⟩) loaded running (by simpa using pc)
  have eval : (program base).evalInst instructions[0]! s = loadSpan s := by
    change (program base).evalInst (.ldp .W64 false .x2 .x3 (.Offset .x0 0)) s = _
    simp [Program.evalInst, Arm64.execInstWithSvc, Arm64.checkAddrSPAligned,
      Arm64.checkRegSPAligned, Arm64.AddrMode.baseReg, Arm64.Reg.x0, Arm64.evalAddrMode,
      Arm64.MemWidth.bytes, loadSpan, first, second, Arm64.Memory.readSized,
      Arm64.State.writeReg]
  exact eval ▸ step

def takeByte (s : State) : State :=
  let start := s.readReg64 .x2
  ((s.writeReg64 .x2 (start + 1#64)).writeReg64 .x6 ((s.mem.read8 start).zeroExtend 64)).advancePC

theorem load_byte {base : BitVec 64} {s : State}
    (loaded : ImageLoaded base s.mem) (running : s.status = .Running)
    (pc : s.pc = base + 24#64)
    (readable : s.mem.canRead (s.readReg64 .x2) 1 = true) :
    Step (program base) s (takeByte s) := by
  have step := stepAt (index := ⟨6, by decide⟩) loaded running pc
  have eval : (program base).evalInst instructions[6]! s = takeByte s := by
    change (program base).evalInst (.ldr .W32 .B8 false .x6 (.PostIndex .x2 1)) s = _
    simp [Program.evalInst, Arm64.execInstWithSvc, Arm64.checkAddrSPAligned,
      Arm64.checkRegSPAligned, Arm64.AddrMode.baseReg, Arm64.Reg.x2, Arm64.evalAddrMode,
      Arm64.MemWidth.bytes, Arm64.Memory.readSized, Arm64.State.writeReg, takeByte,
      readable, BitVec.truncate_eq_setWidth, BitVec.setWidth_setWidth_of_le]
  exact eval ▸ step

def lookupWord (index : Fin 256) (s : State) : State :=
  (s.writeReg64 .x6 ((SnappyModels.Crc32c.tableWords[index.val]!).toBitVec.zeroExtend 64)).advancePC

theorem lookup_word {base : BitVec 64} {s : State} (index : Fin 256)
    (loaded : ImageLoaded base s.mem) (running : s.status = .Running)
    (pc : s.pc = base + 36#64)
    (table : s.readReg64 .x4 = base + BitVec.ofNat 64 tableOffset)
    (offset : s.readReg64 .x6 = BitVec.ofNat 64 index.val) :
    Step (program base) s (lookupWord index s) := by
  let addr := base + BitVec.ofNat 64 (tableOffset + 4 * index.val)
  obtain ⟨_, readable, contents⟩ := loaded.table index
  change s.mem.canRead addr 4 = true at readable
  change s.mem.read32 addr = _ at contents
  have access : s.readReg64 .x4 + (s.readReg64 .x6 <<< 2) = addr := by
    rw [table, offset, BitVec.add_assoc]
    congr 1
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
    omega
  have step := stepAt (index := ⟨9, by decide⟩) loaded running pc
  have eval : (program base).evalInst instructions[9]! s = lookupWord index s := by
    change (program base).evalInst (.ldr .W32 .W32 false .x6 (.RegOffset .x4 .x6 .UXTX 2)) s = _
    have effective : evalAddrMode s (.RegOffset .x4 .x6 .UXTX 2) = (addr, none) := by
      change (s.readReg64 .x4 + (s.readReg64 .x6 <<< 2), none) = _
      rw [access]
    simp [Program.evalInst, Arm64.execInstWithSvc, Arm64.checkAddrSPAligned,
      Arm64.checkRegSPAligned, Arm64.AddrMode.baseReg, Arm64.Reg.x4,
      Arm64.MemWidth.bytes, Arm64.Memory.readSized, Arm64.State.writeReg, lookupWord,
      effective, readable, contents, BitVec.truncate_eq_setWidth,
      BitVec.setWidth_setWidth_of_le]
  exact eval ▸ step

theorem mask_index (word : BitVec 32) :
    word &&& 255#32 = (word.setWidth 8).setWidth 32 := by
  apply BitVec.eq_of_getLsbD_eq_iff.mpr
  intro i within
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_setWidth, decide_eq_true within, Bool.true_and]
  have mask : (255#32).getLsbD i = decide (i < 8) := by
    have ones : 255#32 = (BitVec.allOnes 8).setWidth 32 := rfl
    rw [ones]
    simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_allOnes, decide_eq_true within,
      Bool.true_and]
  rw [mask, Bool.and_comm]

theorem extr_rotate (word : BitVec 32) :
    (((word ++ word) >>> 15).setWidth 32) = (word >>> 15) ||| (word <<< 17) := by
  apply BitVec.eq_of_getLsbD_eq_iff.mpr
  intro i within
  simp only [BitVec.getLsbD_setWidth, decide_eq_true within, Bool.true_and,
    BitVec.getLsbD_ushiftRight, BitVec.getLsbD_append, BitVec.getLsbD_or,
    BitVec.getLsbD_shiftLeft]
  by_cases low : i < 17
  · have left : 15 + i < 32 := by omega
    simp [left, low]
  · have left : ¬15 + i < 32 := by omega
    rw [BitVec.getLsbD_of_ge _ _ (Nat.le_of_not_lt left)]
    simp [left, low, show 15 + i - 32 = i - 17 by omega]


end Snappy.Crc32c.ARM64

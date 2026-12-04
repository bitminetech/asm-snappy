import SnappyProofs.Crc32c.ARM64Run
import SnappyProofs.Crc32c.Digest
import SnappyProofs.Crc32c.ARM64Trace
import SnappyProofs.ARM64Memory

namespace Snappy.Crc32c.ARM64

open Arm64
open SnappyProofs.Crc32c (maskWord)

def complementCRC (s : State) : State := (s.writeReg32 .x5 (~~~s.readReg32 .x5)).advancePC

theorem complement_crc {base : BitVec 64} {s : State}
    (loaded : ImageLoaded base s.mem) (running : s.status = .Running)
    (pc : s.pc = base + 48#64) :
    Step (program base) s (complementCRC s) := by
  have step := stepAt (index := ⟨12, by decide⟩) loaded running pc
  have eval : (program base).evalInst instructions[12]! s = complementCRC s := by
    let word := s.readReg32 .x5
    change (s.writeReg32 .x5
      ((((0#64 ||| ~~~(((word.setWidth 64).setWidth 32 <<< 0).setWidth 64)).setWidth 32).setWidth 64).setWidth 32)).advancePC = _
    simp only [complementCRC, BitVec.shiftLeft_zero, BitVec.zero_or,
      BitVec.setWidth_not (by decide : 32 ≤ 64),
      BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64), BitVec.setWidth_eq]
    rfl
  exact eval ▸ step

def rotateCRC (s : State) : State :=
  (s.writeReg32 .x5 ((s.readReg32 .x5 >>> 15) ||| (s.readReg32 .x5 <<< 17))).advancePC

theorem rotate_crc {base : BitVec 64} {s : State}
    (loaded : ImageLoaded base s.mem) (running : s.status = .Running)
    (pc : s.pc = base + 52#64) :
    Step (program base) s (rotateCRC s) := by
  have step := stepAt (index := ⟨13, by decide⟩) loaded running pc
  have eval : (program base).evalInst instructions[13]! s = rotateCRC s := by
    let word := s.readReg32 .x5
    change (s.writeReg32 .x5 ((((((word ++ word) >>> 15).setWidth 32).setWidth 64).setWidth 32))).advancePC = _
    rw [BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64), BitVec.setWidth_eq, extr_rotate]
    rfl
  exact eval ▸ step

def lowMask (s : State) : State := (s.writeReg32 .x6 0xead8#32).advancePC

theorem mask_low {base : BitVec 64} {s : State}
    (loaded : ImageLoaded base s.mem) (running : s.status = .Running)
    (pc : s.pc = base + 56#64) :
    Step (program base) s (lowMask s) :=
  stepAt (index := ⟨14, by decide⟩) loaded running pc

def highMask (s : State) : State := (s.writeReg32 .x6 0xa282ead8#32).advancePC

theorem mask_high {base : BitVec 64} {s : State}
    (loaded : ImageLoaded base s.mem) (running : s.status = .Running)
    (pc : s.pc = base + 60#64) (low : s.readReg32 .x6 = 0xead8#32) :
    Step (program base) s (highMask s) := by
  have step := stepAt (index := ⟨15, by decide⟩) loaded running pc
  have eval : (program base).evalInst instructions[15]! s = highMask s := by
    change (s.writeReg .W32 .x6
      (((s.readReg32 .x6).setWidth 64 &&& 0xffffffff0000ffff#64) ||| 0xa2820000#64)).advancePC = _
    rw [low]
    rfl
  exact eval ▸ step

def addMask (s : State) : State :=
  (s.writeReg32 .x5 (s.readReg32 .x5 + s.readReg32 .x6)).advancePC

theorem add_mask {base : BitVec 64} {s : State}
    (loaded : ImageLoaded base s.mem) (running : s.status = .Running)
    (pc : s.pc = base + 64#64) :
    Step (program base) s (addMask s) := by
  have step := stepAt (index := ⟨16, by decide⟩) loaded running pc
  have eval : (program base).evalInst instructions[16]! s = addMask s := by
    let word := s.readReg32 .x5
    let mask := s.readReg32 .x6
    change (s.writeReg32 .x5
      (((AddWithCarry32 ((word.setWidth 64).setWidth 32)
        ((((mask.setWidth 64).setWidth 32 <<< 0).setWidth 64).setWidth 32)
        false).1.setWidth 64).setWidth 32)).advancePC = _
    simp only [BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64),
      BitVec.setWidth_eq, BitVec.shiftLeft_zero]
    have sum : (AddWithCarry32 word mask false).1 = word + mask := by
      change ((0#33 + (mask.setWidth 33 + word.setWidth 33)).setWidth 32) = _
      simp [BitVec.setWidth_add, BitVec.add_comm]
    rw [sum]
    rfl
  exact eval ▸ step

def maskedState (s : State) : State :=
  addMask (highMask (lowMask (rotateCRC (complementCRC s))))

private theorem read5_after_write5 (s : State) (word : BitVec 32) :
    ((s.writeReg32 .x5 word).advancePC).readReg32 .x5 = word := by
  change (word.setWidth 64).setWidth 32 = word
  simp

private theorem read6_after_write6 (s : State) (word : BitVec 32) :
    ((s.writeReg32 .x6 word).advancePC).readReg32 .x6 = word := by
  change (word.setWidth 64).setWidth 32 = word
  simp

private theorem read5_after_write6 (s : State) (word : BitVec 32) :
    ((s.writeReg32 .x6 word).advancePC).readReg32 .x5 = s.readReg32 .x5 := rfl

private theorem added_word (s : State) :
    (addMask s).readReg32 .x5 = s.readReg32 .x5 + s.readReg32 .x6 :=
  read5_after_write5 s _

private theorem complement_word (s : State) :
    (complementCRC s).readReg32 .x5 = ~~~s.readReg32 .x5 :=
  read5_after_write5 s _

private theorem rotated_word (s : State) :
    (rotateCRC s).readReg32 .x5 = (s.readReg32 .x5 >>> 15) ||| (s.readReg32 .x5 <<< 17) :=
  read5_after_write5 s _

private theorem low_preserves_word (s : State) :
    (lowMask s).readReg32 .x5 = s.readReg32 .x5 :=
  read5_after_write6 s _

private theorem high_preserves_word (s : State) :
    (highMask s).readReg32 .x5 = s.readReg32 .x5 :=
  read5_after_write6 s _

private theorem high_word (s : State) :
    (highMask s).readReg32 .x6 = 0xa282ead8#32 :=
  read6_after_write6 s _

theorem mask_result (s : State) :
    (maskedState s).readReg32 .x5 = maskWord (s.readReg32 .x5) := by
  unfold maskedState
  rw [added_word, high_preserves_word, high_word, low_preserves_word, rotated_word,
    complement_word]
  rfl


def storeDigest (s : State) : State :=
  (s.setMem (s.mem.write64 (s.readReg64 .x1) (s.readReg64 .x5))).advancePC

theorem store_digest {base : BitVec 64} {s : State}
    (loaded : ImageLoaded base s.mem) (running : s.status = .Running)
    (pc : s.pc = base + 68#64) (writable : s.mem.canWrite (s.readReg64 .x1) 8 = true) :
    Step (program base) s (storeDigest s) := by
  have step := stepAt (index := ⟨17, by decide⟩) loaded running pc
  have eval : (program base).evalInst instructions[17]! s = storeDigest s := by
    change (program base).evalInst (.str .X64 .x5 (.Offset .x1 0)) s = _
    simp [Program.evalInst, Arm64.execInstWithSvc, Arm64.checkAddrSPAligned,
      Arm64.checkRegSPAligned, Arm64.AddrMode.baseReg, Arm64.Reg.x1, Arm64.evalAddrMode,
      Arm64.MemWidth.bytes, Arm64.Memory.writeSized, storeDigest, writable]
  exact eval ▸ step

def markSuccess (s : State) : State := (s.writeReg64 .x0 0).advancePC

theorem mark_success {base : BitVec 64} {s : State}
    (loaded : ImageLoaded base s.mem) (running : s.status = .Running)
    (pc : s.pc = base + 72#64) :
    Step (program base) s (markSuccess s) :=
  stepAt (index := ⟨18, by decide⟩) loaded running pc

theorem return_link {base : BitVec 64} {s : State}
    (loaded : ImageLoaded base s.mem) (running : s.status = .Running)
    (pc : s.pc = base + 76#64) :
    Step (program base) s (s.setPC (s.readReg64 .lr)) :=
  stepAt (index := ⟨19, by decide⟩) loaded running pc

private def advanceTo (base : Addr) (n : Nat) : Addr := base + BitVec.ofNat 64 n

private theorem add_four {pc base : Addr} {offset : Nat} (atSite : pc = advanceTo base offset) :
    pc + 4#64 = advanceTo base (offset + 4) := by
  unfold advanceTo at *
  rw [atSite, BitVec.add_assoc]
  congr 1
  exact BitVec.ofNat_add_ofNat offset 4

def CodeOutputDisjoint (base dest : Addr) : Prop :=
  ∀ (index : Fin words.length) (i : Nat), i < 4 → ∀ j < 8,
    base + BitVec.ofNat 64 (4 * index.val) + BitVec.ofNat 64 i ≠ dest + BitVec.ofNat 64 j

def TableOutputDisjoint (base dest : Addr) : Prop :=
  ∀ (index : Fin 256) (i : Nat), i < 4 → ∀ j < 8,
    base + BitVec.ofNat 64 (tableOffset + 4 * index.val) + BitVec.ofNat 64 i ≠ dest + BitVec.ofNat 64 j

theorem image_after_store {base dest value : Addr} {mem : Memory}
    (loaded : ImageLoaded base mem) (outsideCode : CodeOutputDisjoint base dest)
    (outsideTable : TableOutputDisjoint base dest) : ImageLoaded base (mem.write64 dest value) := by
  constructor
  · intro index
    obtain ⟨aligned, exec, bytes⟩ := loaded.code index
    refine ⟨aligned, ?_, ?_⟩
    · rw [SnappyProofs.ARM64Memory.write64_canExec, exec]
    · rw [SnappyProofs.ARM64Memory.write64_read32_outside _ _ _ _ (outsideCode index), bytes]
  · intro index
    obtain ⟨aligned, read, bytes⟩ := loaded.table index
    refine ⟨aligned, SnappyProofs.ARM64Memory.write64_keeps_readable _ _ _ _ _ read, ?_⟩
    rw [SnappyProofs.ARM64Memory.write64_read32_outside _ _ _ _ (outsideTable index), bytes]

def suffixTrace (base : Addr) (s : State) : List Event :=
  let invert := complementCRC s
  let rotate := rotateCRC invert
  let low := lowMask rotate
  let high := highMask low
  let masked := maskedState s
  let stored := storeDigest masked
  let marked := markSuccess stored
  [observed base s, observed base invert, observed base rotate, observed base low,
    observed base high, observed base masked, observed base stored, observed base marked]

def finishState (s : State) : State :=
  let marked := markSuccess (storeDigest (maskedState s))
  marked.setPC (marked.readReg64 .lr)

set_option maxHeartbeats 1000000 in
theorem suffix {base : Addr} {s : State}
    (loaded : ImageLoaded base s.mem) (running : s.status = .Running)
    (pc : s.pc = base + 48#64) (writable : s.mem.canWrite (s.readReg64 .x1) 8 = true)
    (outsideCode : CodeOutputDisjoint base (s.readReg64 .x1))
    (outsideTable : TableOutputDisjoint base (s.readReg64 .x1)) :
    Run base (suffixTrace base s) s (finishState s) := by
  let invert := complementCRC s
  let rotate := rotateCRC invert
  let low := lowMask rotate
  let high := highMask low
  let masked := maskedState s
  let stored := storeDigest masked
  let marked := markSuccess stored
  have p12 : s.pc = advanceTo base 48 := pc
  have p13 : invert.pc = advanceTo base 52 := add_four p12
  have p14 : rotate.pc = advanceTo base 56 := add_four p13
  have p15 : low.pc = advanceTo base 60 := add_four p14
  have p16 : high.pc = advanceTo base 64 := add_four p15
  have p17 : masked.pc = advanceTo base 68 := add_four p16
  have p18 : stored.pc = advanceTo base 72 := add_four p17
  have p19 : marked.pc = advanceTo base 76 := add_four p18
  have write : masked.mem.canWrite (masked.readReg64 .x1) 8 = true := writable
  have after : ImageLoaded base stored.mem :=
    image_after_store (value := masked.readReg64 .x5) loaded outsideCode outsideTable
  have l12 := complement_crc (s := s) loaded running p12
  have l13 := rotate_crc (s := invert) loaded running p13
  have l14 := mask_low (s := rotate) loaded running p14
  have l15 := mask_high (s := low) loaded running p15 rfl
  have l16 := add_mask (s := high) loaded running p16
  have l17 := store_digest (s := masked) loaded running p17 write
  have l18 := mark_success (s := stored) after running p18
  have l19 := return_link (s := marked) after running p19
  change Run base [observed base s, observed base invert, observed base rotate, observed base low,
    observed base high, observed base masked, observed base stored, observed base marked]
    s (marked.setPC (marked.readReg64 .lr))
  exact .next (beforeReturn p12 (by decide)) l12
    (.next (beforeReturn p13 (by decide)) l13
    (.next (beforeReturn p14 (by decide)) l14
    (.next (beforeReturn p15 (by decide)) l15
    (.next (beforeReturn p16 (by decide)) l16
    (.next (beforeReturn p17 (by decide)) l17
    (.next (beforeReturn p18 (by decide)) l18 (.last p19 l19)))))))


theorem finish_memory (s : State) :
    (finishState s).mem = s.mem.write64 (s.readReg64 .x1)
      ((maskWord (s.readReg32 .x5)).setWidth 64) := by
  change s.mem.write64 (s.readReg64 .x1) ((maskedState s).readReg64 .x5) = _
  have ext : (maskedState s).readReg64 .x5 = ((maskedState s).readReg32 .x5).setWidth 64 := by
    let setup := highMask (lowMask (rotateCRC (complementCRC s)))
    let word := setup.readReg32 .x5 + setup.readReg32 .x6
    change word.setWidth 64 = (((setup.writeReg32 .x5 word).advancePC).readReg32 .x5).setWidth 64
    rw [read5_after_write5]
  rw [ext, mask_result]

def returnEvents (base sp output : Addr) : List Event :=
  [site base 48 sp, site base 52 sp, site base 56 sp, site base 60 sp, site base 64 sp,
   site base 68 sp [] [⟨output, 8⟩], site base 72 sp, site base 76 sp]

set_option maxHeartbeats 1000000 in
theorem suffix_trace {base : Addr} {s : State} (pc : s.pc = base + 48#64) :
    suffixTrace base s = returnEvents base s.sp (s.readReg64 .x1) := by
  let invert := complementCRC s
  let rotate := rotateCRC invert
  let low := lowMask rotate
  let high := highMask low
  let masked := maskedState s
  let stored := storeDigest masked
  let marked := markSuccess stored
  have p12 : s.pc = advanceTo base 48 := pc
  have p13 : invert.pc = advanceTo base 52 := add_four p12
  have p14 : rotate.pc = advanceTo base 56 := add_four p13
  have p15 : low.pc = advanceTo base 60 := add_four p14
  have p16 : high.pc = advanceTo base 64 := add_four p15
  have p17 : masked.pc = advanceTo base 68 := add_four p16
  have p18 : stored.pc = advanceTo base 72 := add_four p17
  have p19 : marked.pc = advanceTo base 76 := add_four p18
  change [observed base s, observed base invert, observed base rotate, observed base low,
    observed base high, observed base masked, observed base stored, observed base marked] = _
  rw [observed_at p12, observed_at p13, observed_at p14, observed_at p15,
    observed_at p16, observed_at p17, observed_at p18, observed_at p19]
  rfl

end Snappy.Crc32c.ARM64

import SnappyProofs.Crc32c.ARM64Run
import SnappyProofs.Crc32c.ARM64Trace

namespace Snappy.Crc32c.ARM64

open Arm64

def setEnd (s : State) : State :=
  (s.writeReg64 .x3 (s.readReg64 .x2 + s.readReg64 .x3)).advancePC

theorem set_end {base : BitVec 64} {s : State}
    (loaded : ImageLoaded base s.mem) (running : s.status = .Running)
    (pc : s.pc = base + 4#64) :
    Step (program base) s (setEnd s) := by
  have step := stepAt (index := ⟨1, by decide⟩) loaded running pc
  have eval : (program base).evalInst instructions[1]! s = setEnd s := by
    let start := s.readReg64 .x2
    let length := s.readReg64 .x3
    change (s.writeReg64 .x3 (AddWithCarry64 start (length <<< 0) false).1).advancePC = _
    rw [BitVec.shiftLeft_zero]
    have sum : (AddWithCarry64 start length false).1 = start + length := by
      change ((0#65 + (length.setWidth 65 + start.setWidth 65)).setWidth 64) = _
      simp [BitVec.setWidth_add, BitVec.add_comm]
    rw [sum]
    rfl
  exact eval ▸ step

def setTable (base : BitVec 64) (s : State) : State :=
  (s.writeReg64 .x4 (base + BitVec.ofNat 64 tableOffset)).advancePC

theorem set_table {base : BitVec 64} {s : State}
    (loaded : ImageLoaded base s.mem) (running : s.status = .Running)
    (pc : s.pc = base + 8#64) :
    Step (program base) s (setTable base s) := by
  have step := stepAt (index := ⟨2, by decide⟩) loaded running pc
  have eval : (program base).evalInst instructions[2]! s = setTable base s := by
    change (s.writeReg64 .x4 (s.pc + BitVec.ofNat 64 (tableOffset - 8))).advancePC = _
    rw [pc, BitVec.add_assoc]
    rfl
  exact eval ▸ step

def initCRC (s : State) : State := (s.writeReg32 .x5 0xffffffff#32).advancePC

theorem init_crc {base : BitVec 64} {s : State}
    (loaded : ImageLoaded base s.mem) (running : s.status = .Running)
    (pc : s.pc = base + 12#64) :
    Step (program base) s (initCRC s) := by
  have step := stepAt (index := ⟨3, by decide⟩) loaded running pc
  have eval : (program base).evalInst instructions[3]! s = initCRC s := by
    change (s.writeReg .W32 .x5 (~~~(0#64 <<< 0))).advancePC = _
    rfl
  exact eval ▸ step

def enterLoop (base : BitVec 64) (s : State) : State :=
  initCRC (setTable base (setEnd (loadSpan s)))

def prologueTrace (base : Addr) (s : State) : List Event :=
  [observed base s, observed base (loadSpan s), observed base (setEnd (loadSpan s)),
    observed base (setTable base (setEnd (loadSpan s)))]

theorem prologue {base : BitVec 64} {s : State}
    (loaded : ImageLoaded base s.mem) (running : s.status = .Running)
    (pc : s.pc = base)
    (first : s.mem.canRead (s.readReg64 .x0) 8 = true)
    (second : s.mem.canRead (s.readReg64 .x0 + 8#64) 8 = true) :
    Prefix base (prologueTrace base s) s (enterLoop base s) := by
  have p1 : (loadSpan s).pc = base + 4#64 := by
    change s.pc + 4#64 = _
    rw [pc]
  have p2 : (setEnd (loadSpan s)).pc = base + 8#64 := by
    change (loadSpan s).pc + 4#64 = _
    rw [p1, BitVec.add_assoc]
    rfl
  have p3 : (setTable base (setEnd (loadSpan s))).pc = base + 12#64 := by
    change (setEnd (loadSpan s)).pc + 4#64 = _
    rw [p2, BitVec.add_assoc]
    rfl
  have p0 : s.pc = base + BitVec.ofNat 64 0 := by simpa using pc
  exact .next (beforeReturn p0 (by decide)) (load_span loaded running pc first second)
    (.next (beforeReturn p1 (by decide)) (set_end loaded running p1)
    (.next (beforeReturn p2 (by decide)) (set_table loaded running p2)
    (.next (beforeReturn p3 (by decide)) (init_crc loaded running p3) (.refl _))))


def entryEvents (base sp descriptor : Addr) : List Event :=
  [site base 0 sp [⟨descriptor, 8⟩, ⟨descriptor + 8#64, 8⟩],
   site base 4 sp, site base 8 sp, site base 12 sp]

theorem prologue_trace {base : Addr} {s : State} (pc : s.pc = base) :
    prologueTrace base s = entryEvents base s.sp (s.readReg64 .x0) := by
  have p0 : s.pc = base + 0#64 := by simpa using pc
  have p1 : (loadSpan s).pc = base + 4#64 := by
    change s.pc + 4#64 = _
    rw [pc]
  have p2 : (setEnd (loadSpan s)).pc = base + 8#64 := by
    change (loadSpan s).pc + 4#64 = _
    rw [p1, BitVec.add_assoc]
    rfl
  have p3 : (setTable base (setEnd (loadSpan s))).pc = base + 12#64 := by
    change (setEnd (loadSpan s)).pc + 4#64 = _
    rw [p2, BitVec.add_assoc]
    rfl
  unfold prologueTrace entryEvents
  rw [observed_at p0, observed_at p1, observed_at p2, observed_at p3]
  rfl

end Snappy.Crc32c.ARM64

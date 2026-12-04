import SnappyProofs.FrameUncompress.ARM64IdentifierBody

namespace Snappy.FrameUncompress.ARM64

open Arm64

set_option maxRecDepth 20000
set_option maxHeartbeats 5000000

def readStack32 (s : State) (dst : Reg) (offset : Addr) : State :=
  (s.writeReg64 dst ((s.mem.read32 (s.sp + offset)).zeroExtend 64)).advancePC

def readStack64 (s : State) (dst : Reg) (offset : Addr) : State :=
  (s.writeReg64 dst (s.mem.read64 (s.sp + offset))).advancePC

theorem loadStack32 (base : Addr) (s : State) (dst : Reg) (offset : Addr)
    (aligned : s.spAligned = true) (readable : s.mem.canRead (s.sp + offset) 4 = true) :
    (program base).evalInst (.ldr .W32 .W32 false dst (.Offset .sp offset)) s =
      readStack32 s dst offset := by
  simp [Program.evalInst, execInstWithSvc, evalAddrMode, checkAddrSPAligned, checkRegSPAligned,
    AddrMode.baseReg, State.readReg64, State.writeReg, Memory.readSized, MemWidth.bytes, readStack32,
    aligned, readable]

theorem loadStack64 (base : Addr) (s : State) (dst : Reg) (offset : Addr)
    (aligned : s.spAligned = true) (readable : s.mem.canRead (s.sp + offset) 8 = true) :
    (program base).evalInst (.ldr .W64 .X64 false dst (.Offset .sp offset)) s =
      readStack64 s dst offset := by
  simp [Program.evalInst, execInstWithSvc, evalAddrMode, checkAddrSPAligned, checkRegSPAligned,
    AddrMode.baseReg, State.readReg64, State.writeReg, Memory.readSized, MemWidth.bytes, readStack64,
    aligned, readable]

def checksumMatches (s : State) : Prop :=
  s.mem.read32 (s.sp + 96#64) = s.mem.read32 (s.sp + 128#64)

private instance (s : State) : Decidable (checksumMatches s) :=
  inferInstanceAs (Decidable (_ = (_ : BitVec 32)))

def checkedChecksum (base : Addr) (s : State) : State :=
  let words := readStack32 (readStack32 s .x9 96) .x10 128
  (compareWord words .x9 (words.readReg32 .x10)).setPC
    (base + if checksumMatches s then 396#64 else 528#64)

def checksumTestRows (s : State) : List Row :=
  let a := readStack32 s .x9 96
  let b := readStack32 a .x10 128
  let c := compareWord b .x9 (b.readReg32 .x10)
  [(⟨95, by decide⟩, s), (⟨96, by decide⟩, a), (⟨97, by decide⟩, b), (⟨98, by decide⟩, c)]

theorem checkStoredChecksum {base : Addr} {s : State} (image : Loaded base s.mem) (running : s.status = .Running)
    (pc : s.pc = base + 380#64) (aligned : s.spAligned = true)
    (result : s.mem.canRead (s.sp + 96#64) 4 = true) (supplied : s.mem.canRead (s.sp + 128#64) 4 = true) :
    WrapperSteps base (checksumTestRows s) s (checkedChecksum base s) := by
  let a := readStack32 s .x9 96
  let b := readStack32 a .x10 128
  let c := compareWord b .x9 (b.readReg32 .x10)
  have pcA : a.pc = base + 384#64 := by simp [a, readStack32, State.advancePC, State.writeReg64, pc, BitVec.add_assoc]
  have pcB : b.pc = base + 388#64 := by simp [b, readStack32, State.advancePC, State.writeReg64, pcA, BitVec.add_assoc]
  have pcC : c.pc = base + 392#64 := by simp [c, compareWord, State.advancePC, State.setPState, pcB, BitVec.add_assoc]
  have first := WrapperSteps.one (s := s) ⟨95, by decide⟩ pc (by decide +kernel) image running
    (loadStack32 base s .x9 96 aligned result)
  have second := WrapperSteps.one (s := a) ⟨96, by decide⟩ pcA (by decide +kernel) image running
    (loadStack32 base a .x10 128 aligned supplied)
  have third := WrapperSteps.one (s := b) ⟨97, by decide⟩ pcB (by decide +kernel) image running
    (compareWordRegisters base b .x9 .x10)
  have digest : b.readReg32 .x9 = s.mem.read32 (s.sp + 96#64) := by
    simp [b, a, readStack32, State.advancePC, State.writeReg64, State.readReg32, State.readReg64,
      RegFile.read, RegFile.write]
  have stored : b.readReg32 .x10 = s.mem.read32 (s.sp + 128#64) := by
    simp [b, a, readStack32, State.advancePC, State.writeReg64, State.readReg32, State.readReg64,
      RegFile.read, RegFile.write]
  have routed : (program base).evalInst (.bCond .NE 136) c = checkedChecksum base s := by
    have branch := branchWordDifferent base b .x9 (b.readReg32 .x10) 136
    change (program base).evalInst (.bCond .NE 136) c =
      c.setPC (c.pc + if b.readReg32 .x9 = b.readReg32 .x10 then 4#64 else 136#64) at branch
    rw [branch, pcC, digest, stored]
    by_cases same : checksumMatches s
    · have eq : s.mem.read32 (s.sp + 96#64) = s.mem.read32 (s.sp + 128#64) := same
      simp [checkedChecksum, c, b, a, same, eq, BitVec.add_assoc]
    · have neq : s.mem.read32 (s.sp + 96#64) ≠ s.mem.read32 (s.sp + 128#64) := same
      simp [checkedChecksum, c, b, a, same, neq, BitVec.add_assoc]
  have fourth := WrapperSteps.one (s := c) ⟨98, by decide⟩ pcC (by decide +kernel) image running routed
  exact first.append (second.append (third.append fourth))

def countDecoded (base : Addr) (s : State) : State :=
  let loaded := readStack64 s .x9 120
  (loaded.writeReg64 .x25 (loaded.readReg64 .x25 + loaded.readReg64 .x9)).setPC (base + 452#64)

def countRows (s : State) : List Row :=
  let a := readStack64 s .x9 120
  let b := (a.writeReg64 .x25 (a.readReg64 .x25 + a.readReg64 .x9)).advancePC
  [(⟨99, by decide⟩, s), (⟨100, by decide⟩, a), (⟨101, by decide⟩, b)]

theorem countDecodedBytes {base : Addr} {s : State} (image : Loaded base s.mem) (running : s.status = .Running)
    (pc : s.pc = base + 396#64) (aligned : s.spAligned = true)
    (readable : s.mem.canRead (s.sp + 120#64) 8 = true) :
    WrapperSteps base (countRows s) s (countDecoded base s) := by
  let a := readStack64 s .x9 120
  let b := (a.writeReg64 .x25 (a.readReg64 .x25 + a.readReg64 .x9)).advancePC
  have pcA : a.pc = base + 400#64 := by simp [a, readStack64, State.advancePC, State.writeReg64, pc, BitVec.add_assoc]
  have pcB : b.pc = base + 404#64 := by simp [b, State.advancePC, State.writeReg64, pcA, BitVec.add_assoc]
  have first := WrapperSteps.one (s := s) ⟨99, by decide⟩ pc (by decide +kernel) image running
    (loadStack64 base s .x9 120 aligned readable)
  have second := WrapperSteps.one (s := a) ⟨100, by decide⟩ pcA (by decide +kernel) image running
    (addRegister base a .x25 .x25 .x9)
  have effect : (program base).evalInst (.b 48) b = countDecoded base s := by
    change b.setPC (b.pc + 48#64) = countDecoded base s
    rw [pcB]
    simp [countDecoded, a, b, State.setPC, State.advancePC, State.writeReg64, BitVec.add_assoc]
  have third := WrapperSteps.one (s := b) ⟨101, by decide⟩ pcB (by decide +kernel) image running effect
  exact first.append (second.append third)

theorem countDecodedValue (base : Addr) (s : State) :
    (countDecoded base s).readReg64 .x25 = s.readReg64 .x25 + s.mem.read64 (s.sp + 120#64) := by
  simp [countDecoded, readStack64, State.readReg64, State.setPC, State.advancePC, State.writeReg64,
    RegFile.read, RegFile.write]

end Snappy.FrameUncompress.ARM64

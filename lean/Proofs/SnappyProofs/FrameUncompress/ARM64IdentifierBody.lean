import SnappyProofs.FrameUncompress.ARM64Identifier
import SnappyProofs.FrameUncompress.ARM64TagDispatch
import SnappyProofs.FrameUncompress.ARM64ScalarRows

namespace Snappy.FrameUncompress.ARM64

open Arm64
open Snappy.UncompressBlock.ARM64 (Access)

set_option maxRecDepth 20000
set_option maxHeartbeats 5000000

def identifierLow (s : State) : BitVec 32 := s.mem.read32 (s.readReg64 .x12)
def identifierHigh (s : State) : BitVec 16 := s.mem.read16 (s.readReg64 .x12 + 4#64)

def lowLoaded (s : State) : State :=
  (s.writeReg64 .x9 ((identifierLow s).zeroExtend 64)).advancePC

def highLoaded (s : State) : State :=
  (s.writeReg64 .x10 ((identifierHigh s).zeroExtend 64)).advancePC

def magicLowHalf (s : State) : State := (s.writeReg64 .x11 0x4e73#64).advancePC
def magicWholeWord (s : State) : State := (s.writeReg64 .x11 0x50614e73#64).advancePC
def magicHigh (s : State) : State := (s.writeReg64 .x11 0x5970#64).advancePC

def lowCheck (base : Addr) (s : State) : State :=
  let words := highLoaded (lowLoaded s)
  let magnitude := magicWholeWord (magicLowHalf words)
  (compareWord magnitude .x9 (magnitude.readReg32 .x11)).setPC
    (base + if identifierLow s = 0x50614e73#32 then 440#64 else 504#64)

def highCheck (base : Addr) (s : State) : State :=
  let high := magicHigh s
  (compareWord high .x10 (high.readReg32 .x11)).setPC
    (base + if s.readReg32 .x10 = 0x5970#32 then 452#64 else 504#64)

private theorem loadLow (base : Addr) (s : State) (readable : s.mem.canRead (s.readReg64 .x12) 4 = true) :
    (program base).evalInst (.ldr .W32 .W32 false .x9 (.Offset .x12 0)) s = lowLoaded s := by
  have input : s.mem.canRead (s.regs.regs 12#5) 4 = true := readable
  simp [Program.evalInst, execInstWithSvc, evalAddrMode, checkAddrSPAligned, checkRegSPAligned,
    AddrMode.baseReg, State.readReg64, State.writeReg, State.writeReg64, State.advancePC, RegFile.read,
    Memory.readSized, MemWidth.bytes, lowLoaded, identifierLow, input]

private theorem loadHigh (base : Addr) (s : State) (readable : s.mem.canRead (s.readReg64 .x12 + 4#64) 2 = true) :
    (program base).evalInst (.ldr .W32 .H16 false .x10 (.Offset .x12 4)) s = highLoaded s := by
  have input : s.mem.canRead (s.regs.regs 12#5 + 4#64) 2 = true := readable
  simp [Program.evalInst, execInstWithSvc, evalAddrMode, checkAddrSPAligned, checkRegSPAligned,
    AddrMode.baseReg, State.readReg64, State.writeReg, State.writeReg64, State.advancePC, RegFile.read,
    Memory.readSized, MemWidth.bytes, highLoaded, identifierHigh, input]

theorem moveWordImmediate (base : Addr) (s : State) (dst : Reg) (immediate : BitVec 16) :
    (program base).evalInst (.moveWide .W32 .MOVZ dst immediate 0) s =
      (s.writeReg64 dst (immediate.zeroExtend 64)).advancePC := by
  simp [Program.evalInst, execInstWithSvc, execMoveWide, State.writeReg]

theorem compareWordRegisters (base : Addr) (s : State) (first second : Reg) :
    (program base).evalInst (.addSubShift .W32 .SUBS .xzr first second .LSL 0) s =
      compareWord s first (s.readReg32 second) := by
  simp [Program.evalInst, execInstWithSvc, execAddSubShift, evalAddSub, compareWord,
    State.readReg, State.writeReg, State.writeReg64, shiftVal, shift32]

def identifierLowRows (s : State) : List Row :=
  let a := lowLoaded s
  let b := highLoaded a
  let c := magicLowHalf b
  let d := magicWholeWord c
  let e := compareWord d .x9 (d.readReg32 .x11)
  [(⟨104, by decide⟩, s), (⟨105, by decide⟩, a), (⟨106, by decide⟩, b),
    (⟨107, by decide⟩, c), (⟨108, by decide⟩, d), (⟨109, by decide⟩, e)]

theorem checkIdentifierLow {base : Addr} {s : State} (image : Loaded base s.mem) (running : s.status = .Running)
    (pc : s.pc = base + 416#64) (low : s.mem.canRead (s.readReg64 .x12) 4 = true)
    (high : s.mem.canRead (s.readReg64 .x12 + 4#64) 2 = true) :
    WrapperSteps base (identifierLowRows s) s (lowCheck base s) := by
  let a := lowLoaded s
  let b := highLoaded a
  let c := magicLowHalf b
  let d := magicWholeWord c
  let e := compareWord d .x9 (d.readReg32 .x11)
  have pcA : a.pc = base + 420#64 := by simp [a, lowLoaded, State.advancePC, State.writeReg64, pc, BitVec.add_assoc]
  have pcB : b.pc = base + 424#64 := by simp [b, highLoaded, State.advancePC, State.writeReg64, pcA, BitVec.add_assoc]
  have pcC : c.pc = base + 428#64 := by simp [c, magicLowHalf, State.advancePC, State.writeReg64, pcB, BitVec.add_assoc]
  have pcD : d.pc = base + 432#64 := by simp [d, magicWholeWord, State.advancePC, State.writeReg64, pcC, BitVec.add_assoc]
  have pcE : e.pc = base + 436#64 := by simp [e, compareWord, State.advancePC, State.setPState, pcD, BitVec.add_assoc]
  have nextRead : a.mem.canRead (a.readReg64 .x12 + 4#64) 2 = true := by
    simpa [a, lowLoaded, State.advancePC, State.writeReg64, State.readReg64, RegFile.read, RegFile.write] using high
  have first := WrapperSteps.one (s := s) ⟨104, by decide⟩ pc (by decide +kernel) image running (loadLow base s low)
  have second := WrapperSteps.one (s := a) ⟨105, by decide⟩ pcA (by decide +kernel) image running (loadHigh base a nextRead)
  have third := WrapperSteps.one (s := b) ⟨106, by decide⟩ pcB (by decide +kernel) image running
    (moveWordImmediate base b .x11 0x4e73)
  have topEffect : (program base).evalInst (.moveWide .W32 .MOVK .x11 0x5061 16) c = d := by
    have lowMagic : c.readReg32 .x11 = 0x4e73#32 := rfl
    simp [Program.evalInst, execInstWithSvc, execMoveWide, State.readReg, lowMagic, d, magicWholeWord,
      State.writeReg]
  have fourth := WrapperSteps.one (s := c) ⟨107, by decide⟩ pcC (by decide +kernel) image running topEffect
  have fifth := WrapperSteps.one (s := d) ⟨108, by decide⟩ pcD (by decide +kernel) image running
    (compareWordRegisters base d .x9 .x11)
  have loadedLow : d.readReg32 .x9 = identifierLow s := by
    simp [d, magicWholeWord, c, magicLowHalf, b, highLoaded, a, lowLoaded, State.advancePC, State.writeReg64,
      State.readReg32, State.readReg64, RegFile.read, RegFile.write]
  have magic : d.readReg32 .x11 = 0x50614e73#32 := by
    simp [d, magicWholeWord, State.advancePC, State.writeReg64, State.readReg32, State.readReg64, RegFile.read, RegFile.write]
  have routed : (program base).evalInst (.bCond .NE 68) e = lowCheck base s := by
    have branch := branchWordDifferent base d .x9 (d.readReg32 .x11) 68
    change (program base).evalInst (.bCond .NE 68) e =
      e.setPC (e.pc + if d.readReg32 .x9 = d.readReg32 .x11 then 4#64 else 68#64) at branch
    rw [branch, pcE, loadedLow, magic]
    by_cases same : identifierLow s = 0x50614e73#32 <;>
      simp [lowCheck, e, d, c, b, a, same, BitVec.add_assoc]
  have sixth := WrapperSteps.one (s := e) ⟨109, by decide⟩ pcE (by decide +kernel) image running routed
  exact first.append (second.append (third.append (fourth.append (fifth.append sixth))))

theorem checkIdentifierHigh {base : Addr} {s : State} (image : Loaded base s.mem) (running : s.status = .Running)
    (pc : s.pc = base + 440#64) :
    ∃ rows, WrapperSteps base rows s (highCheck base s) ∧ rows.length = 3 ∧ rows.map (fun row => row.1.val) = [110, 111, 112] := by
  let a := magicHigh s
  let b := compareWord a .x10 (a.readReg32 .x11)
  have pcA : a.pc = base + 444#64 := by simp [a, magicHigh, State.advancePC, State.writeReg64, pc, BitVec.add_assoc]
  have pcB : b.pc = base + 448#64 := by simp [b, compareWord, State.advancePC, State.setPState, pcA, BitVec.add_assoc]
  have first := WrapperSteps.one (s := s) ⟨110, by decide⟩ pc (by decide +kernel) image running
    (moveWordImmediate base s .x11 0x5970)
  have second := WrapperSteps.one (s := a) ⟨111, by decide⟩ pcA (by decide +kernel) image running
    (compareWordRegisters base a .x10 .x11)
  have preserved : a.readReg32 .x10 = s.readReg32 .x10 := by
    simp [a, magicHigh, State.advancePC, State.writeReg64, State.readReg32, State.readReg64, RegFile.read, RegFile.write]
  have magic : a.readReg32 .x11 = 0x5970#32 := by
    simp [a, magicHigh, State.advancePC, State.writeReg64, State.readReg32, State.readReg64, RegFile.read, RegFile.write]
  have route : (program base).evalInst (.bCond .NE 56) b = highCheck base s := by
    have branch := branchWordDifferent base a .x10 (a.readReg32 .x11) 56
    change (program base).evalInst (.bCond .NE 56) b =
      b.setPC (b.pc + if a.readReg32 .x10 = a.readReg32 .x11 then 4#64 else 56#64) at branch
    rw [branch, pcB, preserved, magic]
    by_cases same : s.readReg32 .x10 = 0x5970#32 <;> simp [highCheck, b, a, same, BitVec.add_assoc]
  have third := WrapperSteps.one (s := b) ⟨112, by decide⟩ pcB (by decide +kernel) image running route
  exact ⟨_, first.append (second.append third), rfl, rfl⟩

def identifierChecked (base : Addr) (s : State) : State :=
  let ready := identifierLengthTest base s
  if s.readReg64 .x28 = 6#64 then
    let lower := lowCheck base ready
    if identifierLow s = 0x50614e73#32 then highCheck base lower else lower
  else ready

/-- A length mismatch branches around both loads. The low comparison routes
around the final comparison when the first four bytes already disagree. -/
def identifierLowTrace (base input : Addr) : List Access :=
  sequentialFetch base [104] ++ [⟨.read, input, 4⟩] ++
    sequentialFetch base [105] ++ [⟨.read, input + 4#64, 2⟩] ++ sequentialFetch base [106, 107, 108, 109]

def identifierTrace (base input size : Addr) (low : BitVec 32) : List Access :=
  sequentialFetch base [102, 103] ++ if size = 6#64 then
    identifierLowTrace base input ++ if low = 0x50614e73#32 then sequentialFetch base [110, 111, 112] else []
  else []

set_option linter.unusedSimpArgs false in
private theorem identifierLowTraceActual {base : Addr} {s : State}
    (replay : WrapperSteps base (identifierLowRows s) s (lowCheck base s)) :
    NativeTrace (identifierLowRows s) = identifierLowTrace base (s.readReg64 .x12) := by
  have low : decoded ⟨104, by decide⟩ = some (.ldr .W32 .W32 false .x9 (.Offset .x12 0)) := by decide +kernel
  have high : decoded ⟨105, by decide⟩ = some (.ldr .W32 .H16 false .x10 (.Offset .x12 4)) := by decide +kernel
  have H106 (x : State) : nativeData (⟨106, by decide⟩, x) = [] := by
    have pure : (decoded ⟨106, by decide⟩).any noData = true := by decide +kernel
    rw [nativeData, nativeNoData (⟨106, by decide⟩, x) pure]
    rfl
  have H107 (x : State) : nativeData (⟨107, by decide⟩, x) = [] := by
    have pure : (decoded ⟨107, by decide⟩).any noData = true := by decide +kernel
    rw [nativeData, nativeNoData (⟨107, by decide⟩, x) pure]
    rfl
  have H108 (x : State) : nativeData (⟨108, by decide⟩, x) = [] := by
    have pure : (decoded ⟨108, by decide⟩).any noData = true := by decide +kernel
    rw [nativeData, nativeNoData (⟨108, by decide⟩, x) pure]
    rfl
  have H109 (x : State) : nativeData (⟨109, by decide⟩, x) = [] := by
    have pure : (decoded ⟨109, by decide⟩).any noData = true := by decide +kernel
    rw [nativeData, nativeNoData (⟨109, by decide⟩, x) pure]
    rfl
  rw [indexedNativeTraceActual replay]
  simp only [indexedNativeTrace, identifierLowRows, List.flatMap_cons, List.flatMap_nil, H106, H107, H108, H109]
  have pointer : (lowLoaded s).readReg64 .x12 = s.readReg64 .x12 := by
    simp [lowLoaded, State.writeReg64, State.advancePC, State.readReg64, RegFile.read, RegFile.write]
  have start : s.readReg64 .x12 + (0 : Addr) = s.readReg64 .x12 := BitVec.add_zero _
  simp only [nativeData, nativeRow, low, high, Option.map_some, Option.getD_some, nativeAccess,
    Snappy.UncompressBlock.ARM64.instructionAccess, evalAddrMode, MemWidth.bytes, pointer, start,
    List.drop_succ_cons, List.drop_zero, List.cons_append, List.nil_append, List.append_nil,
    identifierLowTrace, sequentialFetch, List.map_cons, List.map_nil, address] <;> rfl

theorem validateIdentifier {base : Addr} {s : State} (image : Loaded base s.mem) (running : s.status = .Running)
    (pc : s.pc = base + 408#64)
    (readable : s.readReg64 .x28 = 6#64 → s.mem.canRead (s.readReg64 .x12) 4 = true ∧
      s.mem.canRead (s.readReg64 .x12 + 4#64) 2 = true) :
    ∃ rows final, WrapperSteps base rows s final ∧ rows.length ≤ 11 ∧ final.mem = s.mem ∧
      final.pc = base + (if s.readReg64 .x28 = 6#64 ∧ identifierLow s = 0x50614e73#32 ∧
        identifierHigh s = 0x5970#16 then 452#64 else 504#64) ∧ final = identifierChecked base s ∧
      NativeTrace rows = identifierTrace base (s.readReg64 .x12) (s.readReg64 .x28) (identifierLow s) := by
  obtain ⟨guard, sizeCheck, size, sites⟩ := checkIdentifierLength image running pc
  have guardTrace := nativeTraceOfSites sizeCheck sites (by decide +kernel)
  let ready := identifierLengthTest base s
  by_cases fits : s.readReg64 .x28 = 6#64
  · obtain ⟨low, high⟩ := readable fits
    have atLow : ready.pc = base + 416#64 := by simp [ready, identifierLengthTest, fits, State.setPC]
    have address : ready.readReg64 .x12 = s.readReg64 .x12 := by
      simp [ready, identifierLengthTest, subtractFlags, State.setPC, State.advancePC, State.setPState,
        State.writeReg64, State.readReg64]
    have lowValue : identifierLow ready = identifierLow s := by rw [identifierLow, identifierLow, address]; rfl
    have lowRun := checkIdentifierLow (s := ready) image running atLow
      (by rw [address]; exact low) (by rw [address]; exact high)
    have lowSize : (identifierLowRows ready).length = 6 := rfl
    have lowSchedule := identifierLowTraceActual lowRun
    rw [address] at lowSchedule
    let lower := lowCheck base ready
    by_cases lowMatches : identifierLow s = 0x50614e73#32
    · have atHigh : lower.pc = base + 440#64 := by simp [lower, lowCheck, lowValue, lowMatches, State.setPC]
      obtain ⟨rest, highRun, highSize, highSites⟩ := checkIdentifierHigh (s := lower) image running atHigh
      have highSchedule := nativeTraceOfSites highRun highSites (by decide +kernel)
      refine ⟨_, highCheck base lower, sizeCheck.append (lowRun.append highRun), by simp [size, lowSize, highSize],
        rfl, ?_, by simp [identifierChecked, fits, lowMatches, ready, lower], by
          simp only [NativeTrace, List.flatMap_append] at guardTrace lowSchedule highSchedule ⊢
          rw [guardTrace, lowSchedule, highSchedule, identifierTrace, ite_eq_left fits, ite_eq_left lowMatches]⟩
      have raw12 : ready.regs.regs 12#5 = s.regs.regs 12#5 := address
      have readyMemory : ready.mem = s.mem := rfl
      have highValue : lower.readReg32 .x10 = (identifierHigh s).zeroExtend 32 := by
        simp [lower, lowCheck, magicWholeWord, magicLowHalf, highLoaded, lowLoaded, compareWord, identifierHigh,
          State.setPC, State.advancePC, State.setPState, State.writeReg64, State.readReg32, State.readReg64,
          RegFile.read, RegFile.write, raw12, readyMemory]
      have same : (identifierHigh s).zeroExtend 32 = 0x5970#32 ↔ identifierHigh s = 0x5970#16 := by
        constructor
        · intro matchBytes
          apply BitVec.eq_of_toNat_eq
          have sizes := congrArg BitVec.toNat matchBytes
          rw [BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth_of_le (by decide : 16 ≤ 32)] at sizes
          exact sizes
        · intro matchBytes
          rw [matchBytes]
          rfl
      simp [highCheck, highValue, same, lowMatches, fits, State.setPC]
    · refine ⟨_, lower, sizeCheck.append lowRun, by simp [size, lowSize], rfl, ?_,
        by simp [identifierChecked, fits, lowMatches, lower, ready], ?_⟩
      · simp [lower, lowCheck, lowValue, lowMatches, State.setPC]
      · simp only [NativeTrace, List.flatMap_append] at guardTrace lowSchedule ⊢
        rw [guardTrace, lowSchedule, identifierTrace, ite_eq_left fits, ite_eq_right lowMatches, List.append_nil]
  · refine ⟨_, ready, sizeCheck, by omega, rfl, ?_, by simp [identifierChecked, fits, ready], ?_⟩
    · simp [ready, identifierLengthTest, fits, State.setPC]
    · rw [guardTrace, identifierTrace, ite_eq_right fits, List.append_nil]

end Snappy.FrameUncompress.ARM64

import SnappyProofs.FrameUncompress.ARM64Arguments
import SnappyProofs.FrameUncompress.ARM64Header
import SnappyProofs.FrameUncompress.ARM64ScalarRows

namespace Snappy.FrameUncompress.ARM64

open Arm64

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

def headerAddress (s : State) : Addr := s.readReg64 .x19 + s.readReg64 .x24

private def loadHeader : Instr := .ldr .W32 .W32 false .x9 (.RegOffset .x19 .x24 .UXTX 0)
private def maskType : Instr := .logicalImm .W32 .AND .x10 .x9 0x000000ff000000ff
private def shiftLength : Instr := .bitfield .W32 .UBFM .x28 .x9 8 31

def headerLoaded (s : State) : State :=
  { s with
    regs := s.regs.write 9 ((s.mem.read32 (headerAddress s)).zeroExtend 64)
    pc := s.pc + 4#64}

def typeExtracted (s : State) : State :=
  { s with
    regs := s.regs.write 10 ((s.readReg32 .x9 &&& 255#32).zeroExtend 64)
    pc := s.pc + 4#64}

def lengthExtracted (s : State) : State :=
  { s with
    regs := s.regs.write 28 ((s.readReg32 .x9 >>> 8).zeroExtend 64)
    pc := s.pc + 4#64}

def parsedHeader (s : State) : State := lengthExtracted (typeExtracted (headerLoaded s))

def readHeaderRows (s : State) : List Row :=
  [(⟨27, by decide⟩, s), (⟨28, by decide⟩, headerLoaded s), (⟨29, by decide⟩, typeExtracted (headerLoaded s))]

private theorem loadHeaderEffect (base : Addr) (s : State) (readable : s.mem.canRead (headerAddress s) 4 = true) :
    (program base).evalInst loadHeader s = headerLoaded s := by
  have atAddress : s.mem.canRead (s.regs.regs 19#5 + s.regs.regs 24#5) 4 = true := readable
  simp [Program.evalInst, execInstWithSvc, loadHeader, headerLoaded, headerAddress,
    evalAddrMode, extendVal, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg,
    State.readReg64, State.writeReg, State.writeReg64, State.advancePC, RegFile.read, Memory.readSized,
    MemWidth.bytes, atAddress]

private theorem typeEffect (base : Addr) (s : State) :
    (program base).evalInst maskType s = typeExtracted s := by
  simp [Program.evalInst, execInstWithSvc, maskType, typeExtracted, evalLogical, State.readReg,
    State.readReg32, State.readReg64, State.writeReg, State.writeReg64, State.advancePC, RegFile.read]

private theorem lengthEffect (base : Addr) (s : State) :
    (program base).evalInst shiftLength s = lengthExtracted s := by
  have sameOp : (BitfieldOp.UBFM == BitfieldOp.UBFM) = true := by decide
  simp [Program.evalInst, execInstWithSvc, shiftLength, lengthExtracted, evalBitfield,
    State.readReg, State.readReg32, State.readReg64, State.writeReg, State.writeReg64,
    State.advancePC, RegFile.read, sameOp]
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  omega

theorem readChunkHeader {base : Addr} {s : State} (image : Loaded base s.mem) (running : s.status = .Running)
    (pc : s.pc = base + 108#64) (readable : s.mem.canRead (headerAddress s) 4 = true) :
    WrapperSteps base (readHeaderRows s) s (parsedHeader s) := by
  let loaded := headerLoaded s
  let masked := typeExtracted loaded
  have pcLoad : loaded.pc = base + 112#64 := by simp [loaded, headerLoaded, pc, BitVec.add_assoc]
  have pcMask : masked.pc = base + 116#64 := by simp [masked, typeExtracted, pcLoad, BitVec.add_assoc]
  have first := WrapperSteps.one (s := s) ⟨27, by decide⟩ pc (by decide +kernel) image running
    (loadHeaderEffect base s readable)
  have second := WrapperSteps.one (s := loaded) ⟨28, by decide⟩ pcLoad (by decide +kernel) image running
    (typeEffect base loaded)
  have third := WrapperSteps.one (s := masked) ⟨29, by decide⟩ pcMask (by decide +kernel) image running
    (lengthEffect base masked)
  exact first.append (second.append third)

def headerReadTrace (base input : Addr) : List Snappy.UncompressBlock.ARM64.Access :=
  sequentialFetch base [27] ++ [⟨.read, input, 4⟩] ++ sequentialFetch base [28, 29]

set_option linter.unusedSimpArgs false in
theorem headerReadTraceActual {base : Addr} {s : State}
    (path : WrapperSteps base (readHeaderRows s) s (parsedHeader s)) :
    NativeTrace (readHeaderRows s) = headerReadTrace base (headerAddress s) := by
  have op : decoded ⟨27, by decide⟩ = some loadHeader := by decide +kernel
  have pure28 : (decoded ⟨28, by decide⟩).any noData = true := by decide +kernel
  have pure29 : (decoded ⟨29, by decide⟩).any noData = true := by decide +kernel
  have H28 (cpu : State) : nativeData (⟨28, by decide⟩, cpu) = [] := by
    rw [nativeData, nativeNoData (⟨28, by decide⟩, cpu) pure28]
    rfl
  have H29 (cpu : State) : nativeData (⟨29, by decide⟩, cpu) = [] := by
    rw [nativeData, nativeNoData (⟨29, by decide⟩, cpu) pure29]
    rfl
  rw [indexedNativeTraceActual path]
  simp only [indexedNativeTrace, readHeaderRows, List.flatMap_cons, List.flatMap_nil, H28, H29]
  simp only [nativeData, nativeRow, op, Option.map_some, Option.getD_some, nativeAccess,
    Snappy.UncompressBlock.ARM64.instructionAccess, loadHeader, evalAddrMode, extendVal,
    State.readReg64, MemWidth.bytes, headerAddress, BitVec.shiftLeft_zero,
    List.drop_succ_cons, List.drop_zero, List.cons_append, List.nil_append, List.append_nil,
    headerReadTrace, sequentialFetch, List.map_cons, List.map_nil, address] <;> rfl

theorem parsedFields {s : State} {tag low middle high : UInt8}
    (word : s.mem.read32 (headerAddress s) = packedHeader tag low middle high) :
    ((parsedHeader s).readReg64 .x10).toNat = tag.toNat ∧
      ((parsedHeader s).readReg64 .x28).toNat = EthLib.Base.ByteOrder.ofLE #v[low, middle, high] := by
  let header := s.mem.read32 (headerAddress s)
  change ((((header.zeroExtend 64).truncate 32 &&& 255#32).zeroExtend 64).toNat = tag.toNat ∧
    ((((header.zeroExtend 64).truncate 32) >>> 8).zeroExtend 64).toNat =
      EthLib.Base.ByteOrder.ofLE #v[low, middle, high])
  have truncated : (header.zeroExtend 64).truncate 32 = header := by
    simp
  change header = packedHeader tag low middle high at word
  rw [truncated, word]
  simpa only [BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth_of_le (by decide : 32 ≤ 64)] using
    And.intro (headerTag tag low middle high) (headerLength tag low middle high)

end Snappy.FrameUncompress.ARM64

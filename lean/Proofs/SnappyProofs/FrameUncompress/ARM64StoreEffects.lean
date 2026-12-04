import SnappyProofs.FrameUncompress.ARM64LoadedOpcode
import SnappyProofs.UncompressBlock.ARM64MemoryRelation

namespace Snappy.FrameUncompress.ARM64

open Arm64
open Snappy.UncompressBlock.ARM64 (Access StoresAt writeSized_outside_cells)

set_option maxRecDepth 22000
set_option maxHeartbeats 6500000

set_option linter.unusedSimpArgs false in
private theorem scalarMemory {base : Addr} {s : State} {instruction : Instr} (allowed : scalar instruction = true)
    (nonstore : match instruction with | .str .. | .stp .. => False | _ => True) :
    ((program base).evalInst instruction s).mem = s.mem := by
  cases instruction <;> try contradiction
  all_goals
    simp only [Program.evalInst, execInstWithSvc, execLogicalShift, execAddSubShift, execAddSubImm,
      execMoveWide, execLdr, execLdp, execLogicalImm, execBitfield, execCondSelect, execDataProc2,
      State.advancePC, State.writeReg, State.writeReg64, State.setStatus, State.setPC, State.setPState]
    repeat' first | rfl | split <;> try simp only [State.writeReg64, State.setPC, State.advancePC]

private theorem writeOutside {s : State} {a base : Addr} {width : MemWidth} {value : Addr}
    (untouched : ¬Touched ⟨.write, base, width.bytes⟩ a) :
    (s.mem.writeSized width base value).cells a = s.mem.cells a :=
  writeSized_outside_cells _ _ _ _ _ untouched

set_option linter.unusedSimpArgs false in
private theorem strKeepsCell (base : Addr) (s : State) (width : MemWidth) (source : Reg) (mode : AddrMode) (a : Addr)
    (untouched : ¬StoresAt (nativeAccess s (.str width source mode)) a) :
    ((program base).evalInst (.str width source mode) s).mem.cells a = s.mem.cells a := by
  have apart : ¬Touched ⟨.write, (evalAddrMode s mode).1, width.bytes⟩ a := by
    intro lane
    apply untouched
    exact ⟨_, by simp [nativeAccess, Snappy.UncompressBlock.ARM64.instructionAccess], rfl, lane⟩
  rcases location : evalAddrMode s mode with ⟨effective, _ | ⟨reg, value⟩⟩ <;>
    simp only [location, Prod.fst] at apart <;>
    simp only [Program.evalInst, execInstWithSvc, execStr, location] <;>
    repeat' first | rfl | split <;>
    try (apply writeOutside; exact apart)

set_option linter.unusedSimpArgs false in
private theorem stpKeepsCell (base : Addr) (s : State) (width : RegWidth) (first second : Reg) (mode : AddrMode) (a : Addr)
    (untouched : ¬StoresAt (nativeAccess s (.stp width first second mode)) a) :
    ((program base).evalInst (.stp width first second mode) s).mem.cells a = s.mem.cells a := by
  let size := match width with | .W32 => MemWidth.W32 | .W64 => MemWidth.X64
  let low := (evalAddrMode s mode).1
  have wide : (if width == .W32 then 4 else 8) = size.bytes := by cases width <;> rfl
  have beforePair : nativeAccess s (.stp width first second mode) =
      [⟨.fetch, s.pc, 4⟩, ⟨.write, low, size.bytes⟩, ⟨.write, low + BitVec.ofNat 64 size.bytes, size.bytes⟩] := by
    simp only [nativeAccess, wide, low]
  have lowApart : ¬Touched ⟨.write, low, size.bytes⟩ a := by
    intro lane
    exact untouched ⟨_, beforePair.symm ▸ (by simp), rfl, lane⟩
  have highApart : ¬Touched ⟨.write, low + BitVec.ofNat 64 size.bytes, size.bytes⟩ a := by
    intro lane
    exact untouched ⟨_, beforePair.symm ▸ (by simp), rfl, lane⟩
  have stable :
      ((s.mem.writeSized size low (s.readReg64 first)).writeSized size (low + BitVec.ofNat 64 size.bytes)
        (s.readReg64 second)).cells a = s.mem.cells a :=
    (writeSized_outside_cells _ _ _ _ _ highApart).trans (writeSized_outside_cells _ _ _ _ _ lowApart)
  rcases location : evalAddrMode s mode with ⟨effective, _ | ⟨reg, value⟩⟩ <;>
    simp only [low, location, Prod.fst] at stable
  all_goals
    cases width
    all_goals
      simp only [Program.evalInst, execInstWithSvc, execStp, location]
      split
      · rfl
      · split
        · rfl
        · exact stable

theorem scalarCells (base : Addr) (s : State) (op : Instr) (allowed : scalar op = true)
    (a : Addr) (untouched : ¬StoresAt (nativeAccess s op) a) :
    ((program base).evalInst op s).mem.cells a = s.mem.cells a := by
  cases op with
  | str width register mode => exact strKeepsCell base s width register mode a untouched
  | stp width first second mode => exact stpKeepsCell base s width first second mode a untouched
  | _ => rw [scalarMemory allowed (by trivial)]

end Snappy.FrameUncompress.ARM64

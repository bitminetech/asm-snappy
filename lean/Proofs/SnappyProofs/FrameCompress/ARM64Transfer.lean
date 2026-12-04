import SnappyProofs.FrameCompress.ARM64Schedule
import SnappyProofs.FrameCompress.ARM64Representation
import SnappyProofs.UncompressBlock.ARM64TransferBytes

namespace Snappy.FrameCompress.ARM64

open Arm64 SnappyProofs.ARM64Memory

set_option maxRecDepth 20000
set_option maxHeartbeats 4500000

def transferSize (wide : Bool) : MemWidth := if wide then .X64 else .B8
def transferWidth (wide : Bool) : RegWidth := if wide then .W64 else .W32
def transferBytes (wide : Bool) : Nat := (transferSize wide).bytes

def transferLoad (wide : Bool) : Instr :=
  .ldr (transferWidth wide) (transferSize wide) false .x13
    (.PostIndex .x12 (BitVec.ofNat 64 (transferBytes wide)))

def transferStore (wide : Bool) : Instr :=
  .str (transferSize wide) .x13 (.PostIndex .x24 (BitVec.ofNat 64 (transferBytes wide)))

def fetchedTransfer (wide : Bool) (s : State) : State :=
  let source := s.readReg64 .x12
  let value := s.mem.readSized (transferSize wide) false source
  let next := s.writeReg64 .x12 (source + BitVec.ofNat 64 (transferBytes wide))
  (next.writeReg64 .x13 value).advancePC

def writtenTransfer (wide : Bool) (s : State) : State :=
  let loaded := fetchedTransfer wide s
  let output := s.readReg64 .x24
  let filled := s.mem.writeSized (transferSize wide) output
    (s.mem.readSized (transferSize wide) false (s.readReg64 .x12))
  ((loaded.setMem filled).writeReg64 .x24 (output + BitVec.ofNat 64 (transferBytes wide))).advancePC

private abbrev Site := Fin Image.arm64Words.length

private def address (base : Addr) (site : Site) : Addr :=
  base + BitVec.ofNat 64 (4 * site.val)

def loadSite (raw wide : Bool) : Site :=
  if raw then
    if wide then ⟨95, by decide⟩ else ⟨100, by decide⟩
  else
    if wide then ⟨76, by decide⟩ else ⟨81, by decide⟩

private def storeSite (raw wide : Bool) : Site :=
  if raw then
    if wide then ⟨96, by decide⟩ else ⟨101, by decide⟩
  else
    if wide then ⟨77, by decide⟩ else ⟨82, by decide⟩

private theorem transferDecode (raw wide : Bool) :
    decoded (loadSite raw wide) = some (transferLoad wide) ∧
      decoded (storeSite raw wide) = some (transferStore wide) := by
  cases raw <;> cases wide <;> decide +kernel

private theorem transferNext (base : Addr) (raw wide : Bool) :
    address base (loadSite raw wide) + 4#64 = address base (storeSite raw wide) := by
  cases raw <;> cases wide <;> simp [address, loadSite, storeSite, BitVec.add_assoc]

private theorem transferLoadEffect (base : Addr) (wide : Bool) (s : State)
    (readable : s.mem.canRead (s.readReg64 .x12) (transferBytes wide) = true) :
    (program base).evalInst (transferLoad wide) s = fetchedTransfer wide s := by
  have input : s.mem.canRead (s.regs.regs 12#5) (transferBytes wide) = true := readable
  cases wide <;>
    simp only [transferBytes, transferSize, Bool.false_eq_true, ite_false, ite_true, MemWidth.bytes] at input <;>
    simp [Program.evalInst, execInstWithSvc, transferLoad, fetchedTransfer, transferWidth, transferSize, transferBytes,
      evalAddrMode, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, State.readReg64, State.writeReg,
      State.writeReg64, State.advancePC, RegFile.read, RegFile.write, Memory.readSized, MemWidth.bytes, input]

private theorem transferStoreEffect (base : Addr) (wide : Bool) (s : State)
    (writable : s.mem.canWrite (s.readReg64 .x24) (transferBytes wide) = true) :
    (program base).evalInst (transferStore wide) (fetchedTransfer wide s) = writtenTransfer wide s := by
  have output : s.mem.canWrite (s.regs.regs 24#5) (transferBytes wide) = true := writable
  cases wide <;>
    simp only [transferBytes, transferSize, Bool.false_eq_true, ite_false, ite_true, MemWidth.bytes] at output <;>
    simp [Program.evalInst, execInstWithSvc, transferStore, fetchedTransfer, writtenTransfer, transferSize, transferBytes,
      evalAddrMode, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, State.readReg64, State.writeReg64,
      State.advancePC, State.setMem, RegFile.read, RegFile.write, MemWidth.bytes, output]

/-- The COPY macro's real instruction pair transfers one byte or an eight-byte
word and advances both pointers by precisely that width. -/
theorem transferOnce {base : Addr} {s : State} (raw wide : Bool) (image : Loaded base s.mem)
    (running : s.status = .Running)
    (pc : s.pc = base + if raw then (if wide then 380#64 else 400#64)
      else if wide then 304#64 else 324#64)
    (readable : s.mem.canRead (s.readReg64 .x12) (transferBytes wide) = true)
    (writable : s.mem.canWrite (s.readReg64 .x24) (transferBytes wide) = true) :
    LocalPath base 2 (Schedule.transfer base (4 * (loadSite raw wide).val) (transferBytes wide)
      (s.readReg64 .x12) (s.readReg64 .x24)) s (writtenTransfer wide s) := by
  let loaded := fetchedTransfer wide s
  have atLoad : s.pc = address base (loadSite raw wide) := by
    cases raw <;> cases wide <;> simpa [address, loadSite] using pc
  have atStore : loaded.pc = address base (storeSite raw wide) := by
    change s.pc + 4#64 = _
    rw [atLoad, transferNext]
  have first := LocalPath.one (before := s) (loadSite raw wide) atLoad
    (transferDecode raw wide).1 image running (transferLoadEffect base wide s readable)
  have second := LocalPath.one (before := loaded) (storeSite raw wide) atStore
    (transferDecode raw wide).2 image running (transferStoreEffect base wide s writable)
  have destination : loaded.readReg64 .x24 = s.readReg64 .x24 := by cases wide <;> rfl
  cases raw <;> cases wide <;>
    simpa [Schedule.transfer, Schedule.fetch, Schedule.read, Schedule.write, instructionAccess,
      Snappy.UncompressBlock.ARM64.instructionAccess, evalAddrMode, transferLoad, transferStore,
      transferWidth, transferSize, transferBytes, MemWidth.bytes, address, loadSite, storeSite,
      atLoad, atStore, destination] using first.append second

theorem transferPermissions (wide : Bool) (s : State) (address : Addr) :
    (writtenTransfer wide s).mem.perm address = s.mem.perm address := by
  cases wide <;>
    simp [writtenTransfer, fetchedTransfer, transferSize, transferBytes, State.setMem, State.writeReg64,
      State.advancePC, Memory.writeSized, write8_perm, write64_perm]

theorem transferOutside (wide : Bool) (s : State) (address : Addr)
    (outside : ∀ lane < transferBytes wide, address ≠ s.readReg64 .x24 + BitVec.ofNat 64 lane) :
    (writtenTransfer wide s).mem.cells address = s.mem.cells address := by
  cases wide
  · have separate : address ≠ s.readReg64 .x24 := by
      simpa using outside 0 (by decide)
    simp [writtenTransfer, fetchedTransfer, transferSize, State.setMem, State.writeReg64, State.advancePC,
      Memory.writeSized, Memory.write8, separate]
  · exact write64_cells_outside _ _ _ _ outside

theorem transferData (wide : Bool) (s : State) (lane : Nat) (inside : lane < transferBytes wide) :
    (writtenTransfer wide s).mem.read8 (s.readReg64 .x24 + BitVec.ofNat 64 lane) =
      s.mem.read8 (s.readReg64 .x12 + BitVec.ofNat 64 lane) := by
  let proofState := (s.writeReg64 .x2 (s.readReg64 .x12)).writeReg64 (.gpr 6) (s.readReg64 .x24)
  have checked := Snappy.UncompressBlock.ARM64.Transfer.copied_lane ⟨true, wide⟩ proofState lane inside
  exact checked

end Snappy.FrameCompress.ARM64

import SnappyProofs.FrameUncompress.ARM64LoopEntry
import SnappyProofs.UncompressBlock.ARM64TransferBytes

namespace Snappy.FrameUncompress.ARM64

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
  .str (transferSize wide) .x13 (.PostIndex .x9 (BitVec.ofNat 64 (transferBytes wide)))

def fetchedTransfer (wide : Bool) (s : State) : State :=
  let source := s.readReg64 .x12
  let value := s.mem.readSized (transferSize wide) false source
  let next := s.writeReg64 .x12 (source + BitVec.ofNat 64 (transferBytes wide))
  (next.writeReg64 .x13 value).advancePC

def writtenTransfer (wide : Bool) (s : State) : State :=
  let loaded := fetchedTransfer wide s
  let output := s.readReg64 .x9
  let filled := s.mem.writeSized (transferSize wide) output
    (s.mem.readSized (transferSize wide) false (s.readReg64 .x12))
  ((loaded.setMem filled).writeReg64 .x9 (output + BitVec.ofNat 64 (transferBytes wide))).advancePC

def loadSite (wide : Bool) : Site := if wide then ⟨61, by decide⟩ else ⟨66, by decide⟩
def storeSite (wide : Bool) : Site := if wide then ⟨62, by decide⟩ else ⟨67, by decide⟩

theorem transferDecode (wide : Bool) :
    decoded (loadSite wide) = some (transferLoad wide) ∧ decoded (storeSite wide) = some (transferStore wide) := by
  cases wide <;> decide +kernel

private theorem transferNext (base : Addr) (wide : Bool) :
    address base (loadSite wide) + 4#64 = address base (storeSite wide) := by
  cases wide <;> simp [address, loadSite, storeSite, BitVec.add_assoc]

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
    (writable : s.mem.canWrite (s.readReg64 .x9) (transferBytes wide) = true) :
    (program base).evalInst (transferStore wide) (fetchedTransfer wide s) = writtenTransfer wide s := by
  have output : s.mem.canWrite (s.regs.regs 9#5) (transferBytes wide) = true := writable
  cases wide <;>
    simp only [transferBytes, transferSize, Bool.false_eq_true, ite_false, ite_true, MemWidth.bytes] at output <;>
    simp [Program.evalInst, execInstWithSvc, transferStore, fetchedTransfer, writtenTransfer, transferSize, transferBytes,
      evalAddrMode, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, State.readReg64, State.writeReg64,
      State.advancePC, State.setMem, RegFile.read, RegFile.write, MemWidth.bytes, output]

/-- The COPY macro's real instruction pair transfers one byte or an eight-byte
word and advances both pointers by precisely that width. -/
theorem transferRows {base : Addr} {s : State} (wide : Bool) (image : Loaded base s.mem)
    (running : s.status = .Running)
    (pc : s.pc = base + if wide then 244#64 else 264#64)
    (readable : s.mem.canRead (s.readReg64 .x12) (transferBytes wide) = true)
    (writable : s.mem.canWrite (s.readReg64 .x9) (transferBytes wide) = true) :
    WrapperSteps base [(loadSite wide, s), (storeSite wide, fetchedTransfer wide s)] s (writtenTransfer wide s) := by
  let loaded := fetchedTransfer wide s
  have atLoad : s.pc = address base (loadSite wide) := by
    cases wide <;> simpa [address, loadSite] using pc
  have atStore : loaded.pc = address base (storeSite wide) := by
    change s.pc + 4#64 = _
    rw [atLoad, transferNext]
  have first := WrapperSteps.one (s := s) (loadSite wide) atLoad (transferDecode wide).1 image running
    (transferLoadEffect base wide s readable)
  have second := WrapperSteps.one (s := loaded) (storeSite wide) atStore (transferDecode wide).2 image running
    (transferStoreEffect base wide s writable)
  exact first.append second

theorem transferOnce {base : Addr} {s : State} (wide : Bool) (image : Loaded base s.mem)
    (running : s.status = .Running)
    (pc : s.pc = base + if wide then 244#64 else 264#64)
    (readable : s.mem.canRead (s.readReg64 .x12) (transferBytes wide) = true)
    (writable : s.mem.canWrite (s.readReg64 .x9) (transferBytes wide) = true) :
    ∃ rows, WrapperSteps base rows s (writtenTransfer wide s) ∧ rows.length = 2 :=
  ⟨_, transferRows wide image running pc readable writable, rfl⟩

theorem transferPermissions (wide : Bool) (s : State) (address : Addr) :
    (writtenTransfer wide s).mem.perm address = s.mem.perm address := by
  cases wide <;>
    simp [writtenTransfer, fetchedTransfer, transferSize, transferBytes, State.setMem, State.writeReg64,
      State.advancePC, Memory.writeSized, write8_perm, write64_perm]

theorem transferReadable (wide : Bool) (s : State) (address : Addr) (width : Nat)
    (readable : s.mem.canRead address width = true) :
    (writtenTransfer wide s).mem.canRead address width = true := by
  cases wide
  · exact write8_preserves_readability _ _ _ _ _ readable
  · exact write64_keeps_readable _ _ _ _ _ readable

theorem transferOutside (wide : Bool) (s : State) (address : Addr)
    (outside : ∀ lane < transferBytes wide, address ≠ s.readReg64 .x9 + BitVec.ofNat 64 lane) :
    (writtenTransfer wide s).mem.cells address = s.mem.cells address := by
  cases wide
  · have separate : address ≠ s.readReg64 .x9 := by
      simpa using outside 0 (by decide)
    simp [writtenTransfer, fetchedTransfer, transferSize, State.setMem, State.writeReg64, State.advancePC,
      Memory.writeSized, Memory.write8, separate]
  · exact write64_cells_outside _ _ _ _ outside

theorem transferData (wide : Bool) (s : State) (lane : Nat) (inside : lane < transferBytes wide) :
    (writtenTransfer wide s).mem.read8 (s.readReg64 .x9 + BitVec.ofNat 64 lane) =
      s.mem.read8 (s.readReg64 .x12 + BitVec.ofNat 64 lane) := by
  let proofState := (s.writeReg64 .x2 (s.readReg64 .x12)).writeReg64 (.gpr 6) (s.readReg64 .x9)
  have checked := Snappy.UncompressBlock.ARM64.Transfer.copied_lane ⟨true, wide⟩ proofState lane inside
  exact checked

end Snappy.FrameUncompress.ARM64

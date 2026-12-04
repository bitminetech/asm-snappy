import SnappyProofs.UncompressBlock.ARM64Replay

namespace Snappy.UncompressBlock.ARM64

open Arm64

/-- A literal reads the source Span. A backward reference reads an already
initialized output prefix. Both loops transfer one or eight bytes. -/
structure Transfer where
  literal : Bool
  wide : Bool

def Transfer.index (transfer : Transfer) : Nat :=
  match transfer.literal, transfer.wide with
  | true, true => 36
  | true, false => 41
  | false, true => 80
  | false, false => 85

def Transfer.source (transfer : Transfer) : BitVec 5 := if transfer.literal then 2 else 11
def Transfer.temporary (transfer : Transfer) : BitVec 5 := if transfer.literal then 11 else 12
def Transfer.size (transfer : Transfer) : MemWidth := if transfer.wide then .X64 else .B8
def Transfer.width (transfer : Transfer) : RegWidth := if transfer.wide then .W64 else .W32

def Transfer.load (transfer : Transfer) : Instr :=
  .ldr transfer.width transfer.size false (.gpr transfer.temporary)
    (.PostIndex (.gpr transfer.source) (BitVec.ofNat 64 transfer.size.bytes))

def Transfer.store (transfer : Transfer) : Instr :=
  .str transfer.size (.gpr transfer.temporary)
    (.PostIndex (.gpr 6) (BitVec.ofNat 64 transfer.size.bytes))

private theorem transfer_image (transfer : Transfer) :
    transfer.index < Image.arm64Words.length ∧ transfer.index + 1 < Image.arm64Words.length ∧
    decoded transfer.index = some transfer.load ∧ decoded (transfer.index + 1) = some transfer.store := by
  rcases transfer with ⟨literal, wide⟩
  cases literal <;> cases wide <;> decide +kernel

def Transfer.sourceAddress (transfer : Transfer) (state : State) : Address :=
  state.regs.regs transfer.source

def outputCursor (state : State) : Address := state.regs.regs 6

def Transfer.value (transfer : Transfer) (state : State) : BitVec 64 :=
  state.mem.readSized transfer.size false (transfer.sourceAddress state)

def Transfer.afterLoad (transfer : Transfer) (initial : State) : State :=
  let source := transfer.sourceAddress initial
  let value := transfer.value initial
  let regs := initial.regs.write transfer.source (source + BitVec.ofNat 64 transfer.size.bytes)
  { initial with
    regs := regs.write transfer.temporary value
    pc := initial.pc + 4 }

def Transfer.after (transfer : Transfer) (initial : State) : State :=
  let loaded := transfer.afterLoad initial
  let output := outputCursor initial
  { loaded with
    regs := loaded.regs.write 6 (output + BitVec.ofNat 64 transfer.size.bytes)
    mem := initial.mem.writeSized transfer.size output (transfer.value initial)
    pc := initial.pc + 8 }

set_option linter.unusedSimpArgs false in
private theorem transfer_load_effect (base : Address) (initial : State) (transfer : Transfer)
    (readable : initial.mem.canRead (transfer.sourceAddress initial) transfer.size.bytes = true) :
    (program base).evalInst transfer.load initial = transfer.afterLoad initial := by
  rcases transfer with ⟨literal, wide⟩
  cases literal <;> cases wide <;>
    simp only [Transfer.sourceAddress, Transfer.source, Transfer.size, ite_true, ite_false,
      Bool.false_eq_true, MemWidth.bytes] at readable <;>
    simp [Program.evalInst, execInstWithSvc, Transfer.load, Transfer.afterLoad, Transfer.width,
      Transfer.sourceAddress, Transfer.source, Transfer.size, Transfer.temporary, Transfer.value,
      evalAddrMode, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, State.readReg64,
      State.writeReg, State.writeReg64, State.setStatus, State.advancePC, RegFile.read, RegFile.write,
      readable, Memory.readSized] <;> exact readable

set_option linter.unusedSimpArgs false in
private theorem transfer_store_effect (base : Address) (initial : State) (transfer : Transfer)
    (writable : initial.mem.canWrite (outputCursor initial) transfer.size.bytes = true) :
    (program base).evalInst transfer.store (transfer.afterLoad initial) = transfer.after initial := by
  rcases transfer with ⟨literal, wide⟩
  cases literal <;> cases wide <;>
    simp only [outputCursor, Transfer.size, ite_true, ite_false, Bool.false_eq_true, MemWidth.bytes] at writable <;>
    simp [Program.evalInst, execInstWithSvc, Transfer.store, Transfer.after, Transfer.afterLoad,
      Transfer.sourceAddress, Transfer.source, Transfer.size, Transfer.temporary, Transfer.value,
      outputCursor, evalAddrMode, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg,
      State.readReg64, State.writeReg64, State.setStatus, State.advancePC, State.setMem, RegFile.read,
      RegFile.write, writable, BitVec.add_assoc] <;> exact writable

private theorem transfer_address_next (base : Address) (transfer : Transfer) :
    base + BitVec.ofNat 64 (4 * transfer.index) + 4#64 =
      base + BitVec.ofNat 64 (4 * (transfer.index + 1)) := by
  rcases transfer with ⟨literal, wide⟩
  cases literal <;> cases wide <;> simp [Transfer.index, BitVec.add_assoc]

/-- Replay the real load/store pair after independently establishing the two
memory grants. On a copy path the readable grant is for initialized output. -/
theorem replay_transfer {base : Address} {initial : State} (transfer : Transfer)
    (running : initial.status = .Running) (loaded : ImageLoaded base initial.mem)
    (pc : initial.pc = base + BitVec.ofNat 64 (4 * transfer.index))
    (readable : initial.mem.canRead (transfer.sourceAddress initial) transfer.size.bytes = true)
    (writable : initial.mem.canWrite (outputCursor initial) transfer.size.bytes = true) :
    ∃ trace, TracedSteps base 2 trace initial (transfer.after initial) := by
  obtain ⟨loadInside, storeInside, loadDecoded, storeDecoded⟩ := transfer_image transfer
  let mid := transfer.afterLoad initial
  have loadEffect := transfer_load_effect base initial transfer readable
  have storeEffect := transfer_store_effect base initial transfer writable
  have loadFetch : (program base).fetchMem initial.mem initial.pc = some transfer.load := by
    rw [pc, fetch_word loaded loadInside, loadDecoded]
  have midRunning : mid.status = .Running := running
  have midPC : mid.pc = base + BitVec.ofNat 64 (4 * (transfer.index + 1)) := by
    change initial.pc + 4#64 = _
    rw [pc, transfer_address_next]
  have midImage : ImageLoaded base mid.mem := loaded
  have storeFetch : (program base).fetchMem mid.mem mid.pc = some transfer.store := by
    rw [midPC, fetch_word midImage storeInside, storeDecoded]
  have second : TracedSteps base 1 (instructionAccess mid transfer.store ++ []) mid
      (transfer.after initial) := by
    rw [← storeEffect]
    exact .step ⟨transfer.index + 1, storeInside, midPC, storeDecoded⟩ midRunning storeFetch (.done _)
  refine ⟨instructionAccess initial transfer.load ++ (instructionAccess mid transfer.store ++ []),
    .step ⟨transfer.index, loadInside, pc, loadDecoded⟩ running loadFetch ?_⟩
  rw [loadEffect]
  exact second


/-- A transfer confined to the output Span leaves the complete memory cells
outside that Span unchanged, including executable and input bytes. -/
theorem Transfer.writes_only_output {call current : State} (transfer : Transfer)
    (prior : CellsUnchangedOutsideOutput call current)
    (granted : ∀ lane < transfer.size.bytes,
      OutputByte call (outputCursor current + BitVec.ofNat 64 lane)) :
    CellsUnchangedOutsideOutput call (transfer.after current) := by
  intro address outside
  have avoid (lane : Nat) (inside : lane < transfer.size.bytes) :
      address ≠ outputCursor current + BitVec.ofNat 64 lane := by
    intro eq
    exact outside (eq.symm ▸ granted lane inside)
  show (transfer.after current).mem.cells address = call.mem.cells address
  rw [← prior address outside]
  rcases transfer with ⟨literal, wide⟩
  cases wide
  · have h0 : address ≠ outputCursor current := by simpa using avoid 0 (by change 0 < 1; decide)
    simp [Transfer.after, Transfer.size, Memory.writeSized, Memory.write8, h0]
  · have h0 : address ≠ outputCursor current := by simpa using avoid 0 (by change 0 < 8; decide)
    have h1 : address ≠ outputCursor current + 1#64 := avoid 1 (by change 1 < 8; decide)
    have h2 : address ≠ outputCursor current + 2#64 := avoid 2 (by change 2 < 8; decide)
    have h3 : address ≠ outputCursor current + 3#64 := avoid 3 (by change 3 < 8; decide)
    have h4 : address ≠ outputCursor current + 4#64 := avoid 4 (by change 4 < 8; decide)
    have h5 : address ≠ outputCursor current + 5#64 := avoid 5 (by change 5 < 8; decide)
    have h6 : address ≠ outputCursor current + 6#64 := avoid 6 (by change 6 < 8; decide)
    have h7 : address ≠ outputCursor current + 7#64 := avoid 7 (by change 7 < 8; decide)
    simp [Transfer.after, Transfer.size, Memory.writeSized, Memory.write64, Memory.write8,
      h0, h1, h2, h3, h4, h5, h6, h7]

end Snappy.UncompressBlock.ARM64

import SnappyProofs.FrameUncompress.RISCV64ReaderEntry

noncomputable section

namespace Snappy.FrameUncompress.RISCV64

open LeanRV64D LeanRV64D.Functions SnappyProofs.RISCV64Scalar
open Snappy.ReadLength.RISCV64 (AccessGrants ReadGrant WriteGrant seeded)
open Snappy.GetUncompressedLength.RISCV64 (PermissionsAgree)

private theorem stackRead {start : Invocation} (entry : Entry start) (cursor : Cursor start)
    (sp : cursor.cpu.reg 2 = start.place.stack) (slot : Fin 16)
    (state : RegisterMachine) (stable : SystemRegistersAgree start.machine state) :
    ReadGrant cursor.memory state (stackSlot start.place slot) 8 := by
  obtain ⟨_, owned, alignment⟩ := stackRowAddress entry cursor.cpu sp slot
  have member : start.place.frame ∈ start.place.mutable := by simp [Placement.mutable]
  exact entry.grants.read state cursor.memory _ 8 stable cursor.grantsStable
    ⟨_, List.mem_append_right _ member, owned⟩ (.inr (.inr ⟨rfl, alignment⟩))

private theorem stackWrite {start : Invocation} (entry : Entry start) (cursor : Cursor start)
    (sp : cursor.cpu.reg 2 = start.place.stack) (slot : Fin 16)
    (state : RegisterMachine) (stable : SystemRegistersAgree start.machine state)
    {memory : Memory} (permission : PermissionsAgree start.memory memory) :
    WriteGrant memory state (stackSlot start.place slot) 8 := by
  obtain ⟨_, owned, alignment⟩ := stackRowAddress entry cursor.cpu sp slot
  have member : start.place.frame ∈ start.place.mutable := by simp [Placement.mutable]
  exact entry.grants.write state memory _ 8 stable permission ⟨_, member, owned⟩ (.inr (.inr ⟨rfl, alignment⟩))

theorem readerAccess {start : Invocation} (entry : Entry start) (cursor : Cursor start)
    {offset count : Nat} (ready : ReaderReady start cursor offset count) :
    AccessGrants (readerInvocation cursor offset count) := by
  let pointer := cursor.memory.read64 (cursor.cpu.reg 10)
  let afterPair := Snappy.ReadLength.RISCV64.afterWrite cursor.machine cursor.cpu 2 12 pointer
  let afterView := Snappy.ReadLength.RISCV64.afterWriteView cursor.cpu 2 12 pointer
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · change ReadGrant cursor.memory (seeded cursor.machine cursor.cpu 2) (cursor.cpu.reg 10) 8
    rw [ready.input]
    exact stackRead entry cursor ready.sp 10 _ (cursor.system.trans (SystemRegistersAgree.setNextPC cursor.machine _))
  · change ReadGrant cursor.memory (seeded afterPair afterView 2) (cursor.cpu.reg 10 + 8#64) 8
    rw [ready.input, slotWordNext _ 10 (by decide)]
    have pairStable := Snappy.ReadLength.RISCV64.afterWrite_system cursor.machine cursor.cpu 2 12 pointer
    exact stackRead entry cursor ready.sp 11 _
      ((cursor.system.trans pairStable).trans (SystemRegistersAgree.setNextPC afterPair (afterView.pc + 2#64)))
  · intro state _ shared i small
    have leaf := readerLeafEntry entry cursor ready
    have size : (readerPlacement start.place offset count).bytes.length ≤ count := by
      have h := leaf.inputSize
      exact h
    have less : i < (readerPlacement start.place offset count).bytes.length := small
    have fit := ready.range
    have owns := payloadContained entry (offset := offset + i) (length := 1) (by omega)
    have source : start.place.encoded ∈ start.place.borrowed := by simp [Placement.borrowed]
    change ReadGrant cursor.memory state ((start.place.data + BitVec.ofNat 64 offset) + BitVec.ofNat 64 i) 1
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact entry.grants.read state cursor.memory _ 1 (cursor.system.trans shared) cursor.grantsStable
      ⟨_, List.mem_append_left _ source, owns⟩ (.inl rfl)
  · intro state shared
    exact stackWrite entry cursor ready.sp 12 state (cursor.system.trans shared) cursor.grantsStable
  · intro state value shared
    change WriteGrant (cursor.memory.write64 (stackSlot start.place 12) value) state (stackSlot start.place 12 + 8#64) 8
    rw [slotWordNext _ 12 (by decide)]
    exact stackWrite entry cursor ready.sp 13 state (cursor.system.trans shared) (cursor.grantsStable.write64 _ _)

end Snappy.FrameUncompress.RISCV64

namespace Snappy.FrameUncompress.RISCV64

open LeanRV64D SnappyProofs.RISCV64Scalar
open Snappy.ReadLength.RISCV64 (WritableFetchGrants Region separatedPoint containsOffset)
open Snappy.GetUncompressedLength.RISCV64 (containsSubregion)
open Snappy.Uncompress.RISCV64 (scanPerm)

theorem readerPlatformFetch {start : Invocation} (entry : Entry start) (cursor : Cursor start)
    (offset count : Nat) : WritableFetchGrants (readerInvocation cursor offset count) := by
  intro memory machine cells ram system i bound
  have member : (⟨readerBase start.place.code, 76⟩ : Region) ∈ start.place.executable := by simp [Placement.executable]
  exact entry.grants.readerFetch machine memory i (cursor.system.trans system) ram
    (fun address inside => (cells address inside).trans
      (borrowedCells entry cursor (List.mem_append_left _ member) inside)) bound

theorem readerCallEntry {start : Invocation} (entry : Entry start) (cursor : Cursor start)
    {offset count : Nat} (ready : ReaderReady start cursor offset count)
    (fetch : WritableFetchGrants (readerInvocation cursor offset count)) :
    Snappy.ReadLength.RISCV64.callEntry (readerInvocation cursor offset count) := by
  refine ⟨readerLeafEntry entry cursor ready, readerAccess entry cursor ready, fetch, ?_, ?_⟩
  · change cursor.memory.canExec (cursor.cpu.reg 1) 2 = true
    rw [ready.ra, cursor.grantsStable.2.2]
    have grant := entry.executable (⟨start.place.code, 500⟩ : Region) (by simp [Placement.executable])
    exact scanPerm (check := (·.x)) 268 2 230 grant
  · intro i small overlap
    change (⟨stackSlot start.place 12, 16⟩ : Region).contains (cursor.cpu.reg 1 + BitVec.ofNat 64 i) 1 at overlap
    rw [ready.ra, BitVec.add_assoc, ← BitVec.ofNat_add] at overlap
    have member : (⟨start.place.code, 500⟩ : Region) ∈ start.place.executable := by simp [Placement.executable]
    have inCode := containsOffset (entryExecutable entry member) (offset := 268 + i) (width := 1)
      (by change 268 + i + 1 ≤ 500; omega) (by decide)
    have inStack := containsSubregion (stackContained entry (offset := 96) (length := 16) (by decide)) overlap
    exact separatedPoint (entry.writeSeparate start.place.frame (by simp [Placement.mutable]) _
      (List.mem_append_left _ member)) inStack inCode

end Snappy.FrameUncompress.RISCV64

import SnappyProofs.GetUncompressedLength.RISCV64Expected

noncomputable section

namespace Snappy.GetUncompressedLength.RISCV64

open LeanRV64D LeanRV64D.Functions SnappyProofs.RISCV64Scalar
open Snappy.Crc32c.RISCV64 (DecodeProfile LoadedSite Site)
open Snappy.ReadLength.RISCV64 (Region separatedPoint containsOffset)
open SnappyProofs.ARM64Memory

structure Cursor (start : Invocation) where
  machine : RegisterMachine
  cpu : CPU
  memory : Memory
  registers : RegistersAgree machine cpu
  ram : RAMAgrees memory machine
  system : SystemRegistersAgree start.machine machine
  permissions : PermissionsAgree start.memory memory
  cells : ∀ a, ¬PermittedWrite start.place a 1 → memory.cells a = start.memory.cells a
  raw : ∀ a, ¬PermittedWrite start.place a 1 → machine.mem.get? a.toNat = start.machine.mem.get? a.toNat

def startCursor {start : Invocation} (entry : Entry start) : Cursor start :=
  ⟨start.machine, start.view, start.memory, entry.registers, entry.ram, fun _ _ => rfl,
    ⟨fun _ _ read => read, fun _ _ => rfl, fun _ _ => rfl⟩, fun _ _ => rfl, fun _ _ => rfl⟩

theorem stackWithin {start : Invocation} (entry : Entry start) {offset width : Nat}
    (limit : offset + width ≤ 112) (positive : 0 < width) : start.place.stack.contains (start.place.stackAt offset) width := by
  apply containsOffset (entry.valid start.place.stack (by simp)) _ positive
  simpa only [entry.stackSize] using limit

theorem stackAt_add (p : Placement) (a b : Nat) : p.stackAt a + BitVec.ofNat 64 b = p.stackAt (a + b) := by
  simp [Placement.stackAt, BitVec.ofNat_add, BitVec.add_assoc]

theorem byteOffsetNat {r : Region} (valid : r.valid) {offset : Nat} (small : offset < r.size) :
    (r.base + BitVec.ofNat 64 offset).toNat = r.base.toNat + offset := by
  unfold Region.valid at valid
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : offset < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : r.base.toNat + offset < 2 ^ 64)]

theorem containsSubregion {outer inner : Region} {address : Addr} {n : Nat}
    (enclosed : outer.contains inner.base inner.size) (inside : inner.contains address n) : outer.contains address n := by
  unfold Region.contains at enclosed inside ⊢
  omega

theorem outputWordInside {start : Invocation} (entry : Entry start) {a : Addr} {n : Nat}
    (inner : start.place.outputWord.contains a n) : start.place.output.contains a n := by
  have full : start.place.output.contains start.place.outputWord.base start.place.outputWord.size := by
    refine ⟨Nat.le_refl _, ?_⟩
    change start.place.output.base.toNat + 8 ≤ start.place.output.base.toNat + start.place.output.size
    have limit := entry.outputSize
    omega
  exact containsSubregion full inner

theorem regionReadonly {start : Invocation} (entry : Entry start) {r : Region}
    (rListed : r ∈ [start.place.wrapperCode, start.place.readerCode, start.place.header, start.place.payload])
    {a : Addr} (inside : r.contains a 1) : ¬PermittedWrite start.place a 1 := by
  intro interference
  have stackApart := entry.stackSeparate r (List.mem_append_left [start.place.output] rListed)
  rcases interference with stack | output
  · exact separatedPoint stackApart stack inside
  · exact separatedPoint (entry.outputSeparate r rListed) (outputWordInside entry output) inside

theorem cursorExecutable {start : Invocation} (entry : Entry start) (cursor : Cursor start) :
    ExecutableCellsAgree start cursor.memory := by
  intro a either
  rcases either with wrapper | reader
  · exact cursor.cells a (regionReadonly entry (by simp) wrapper)
  · exact cursor.cells a (regionReadonly entry (by simp) reader)

theorem cursorProfile {start : Invocation} (entry : Entry start) (cursor : Cursor start) : DecodeProfile cursor.machine := by
  refine ⟨?_, ?_, ?_⟩
  · exact (cursor.system .misa (by unfold IsSystemRegister; decide +kernel)).trans entry.decoder.misaValue
  · exact (cursor.system .cur_privilege (by unfold IsSystemRegister; decide +kernel)).trans entry.decoder.privilege
  · exact (cursor.system .mseccfg (by unfold IsSystemRegister; decide +kernel)).trans entry.decoder.security

theorem cursorBare {start : Invocation} (entry : Entry start) (cursor : Cursor start) : BareMachine cursor.machine := by
  obtain ⟨saved, holds, machine⟩ := entry.bare.status
  exact ⟨(cursorProfile entry cursor).privilege, saved,
    (cursor.system .mstatus (by unfold IsSystemRegister; decide +kernel)).trans holds, machine⟩

theorem cursorKeepsImage {start : Invocation} (entry : Entry start) (cursor : Cursor start)
    (site : Site) (known : site ∈ sites) : LoadedSite cursor.memory (start.place.code + BitVec.ofNat 64 site.1) site := by
  have former := entry.wrapperImage site known
  have size := siteFits site known
  have bytes (width : Nat) (bound : site.1 + width ≤ 76) (i : Nat) (small : i < width) :
      cursor.memory.cells (start.place.code + BitVec.ofNat 64 site.1 + BitVec.ofNat 64 i) =
        start.memory.cells (start.place.code + BitVec.ofNat 64 site.1 + BitVec.ofNat 64 i) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    apply cursorExecutable entry cursor
    exact Or.inl (containsOffset entry.geometry.outer (by change site.1 + i + 1 ≤ 76; omega) (by decide))
  show (match site.2.1 with
    | .compressed word => cursor.memory.read16 (start.place.code + BitVec.ofNat 64 site.1) = word
    | .base word => cursor.memory.read32 (start.place.code + BitVec.ofNat 64 site.1) = word)
  change (match site.2.1 with
    | .compressed word => start.memory.read16 (start.place.code + BitVec.ofNat 64 site.1) = word
    | .base word => start.memory.read32 (start.place.code + BitVec.ofNat 64 site.1) = word) at former
  cases encoded : site.2.1 with
  | compressed word =>
    rw [encoded] at former size
    change site.1 + 2 ≤ 74 at size
    have low := bytes 2 (by omega) 0 (by decide)
    have high := bytes 2 (by omega) 1 (by decide)
    have unchanged : cursor.memory.read16 (start.place.code + BitVec.ofNat 64 site.1) =
        start.memory.read16 (start.place.code + BitVec.ofNat 64 site.1) := by
      simp only [Arm64.Memory.read16, Arm64.Memory.read8, low, high]
    exact unchanged.trans former
  | base word =>
    rw [encoded] at former size
    change site.1 + 4 ≤ 74 at size
    have low := bytes 4 (by omega) 0 (by decide)
    have middle := bytes 4 (by omega) 1 (by decide)
    have third := bytes 4 (by omega) 2 (by decide)
    have high := bytes 4 (by omega) 3 (by decide)
    have unchanged : cursor.memory.read32 (start.place.code + BitVec.ofNat 64 site.1) =
        start.memory.read32 (start.place.code + BitVec.ofNat 64 site.1) := by
      simp only [Arm64.Memory.read32, Arm64.Memory.read8, low, middle, third, high]
    exact unchanged.trans former

theorem cursorRetires {start : Invocation} (entry : Entry start) (cursor : Cursor start)
    {site : Site} (located : siteAt site.1 = some site) (pc : cursor.cpu.pc = start.place.code + BitVec.ofNat 64 site.1)
    (aligned : Sail.BitVec.access cursor.cpu.pc 0 = 0#1) {final : RegisterMachine}
    (step : (retireScalar site.2.1.bytes.length site.2.2).run cursor.machine = .ok true final) :
    Step start.place.code start.place.readerBase (observed cursor.cpu site) cursor.machine final := by
  have known := List.mem_of_find?_eq_some located
  have bound := siteFits site known
  have positive : 0 < site.2.1.bytes.length := by
    cases site.2.1 with
    | compressed => change 0 < 2; decide
    | base => change 0 < 4; decide
  have physical := entry.grants.outerFetch cursor.machine cursor.memory site.1 cursor.system
    (fun a inCode => cursorExecutable entry cursor a (Or.inl inCode)) cursor.ram (by omega)
  have loaded := cursorKeepsImage entry cursor site known
  rw [← pc] at physical loaded
  exact .wrapper ⟨cursor.cpu, site, located, cursor.registers, pc,
    retireLoaded cursor.machine final cursor.memory cursor.cpu.pc known loaded cursor.registers.pc aligned
      (cursorProfile entry cursor) (cursorBare entry cursor) cursor.ram physical step, rfl⟩

def Cursor.advance {start : Invocation} (cursor : Cursor start) {final : RegisterMachine} {v : CPU}
    (registers : RegistersAgree final v) (same : SystemRegistersAgree cursor.machine final)
    (unchanged : final.mem = cursor.machine.mem) : Cursor start :=
  ⟨final, v, cursor.memory, registers, by intro a mapped; rw [unchanged]; exact cursor.ram a mapped,
    cursor.system.trans same, cursor.permissions, cursor.cells, by intro a out; rw [unchanged]; exact cursor.raw a out⟩

theorem containedAt {outer : Region} (valid : outer.valid) {address : Addr} {size : Nat}
    (contains : outer.contains address size) {i : Nat} (small : i < size) :
    (address + BitVec.ofNat 64 i).toNat = address.toNat + i ∧
      outer.contains (address + BitVec.ofNat 64 i) 1 := by
  have subValid : (⟨address, size⟩ : Region).valid := by
    unfold Region.valid at valid ⊢
    unfold Region.contains at contains
    dsimp only
    omega
  exact ⟨byteOffsetNat subValid small, containsSubregion contains
    (containsOffset subValid (offset := i) (width := 1) (by change i + 1 ≤ size; omega) (by decide))⟩

theorem byteOfWrite {start : Invocation} (entry : Entry start) {address : Addr}
    (allowed : PermittedWrite start.place address 8) {i : Nat} (small : i < 8) :
    (address + BitVec.ofNat 64 i).toNat = address.toNat + i ∧
      PermittedWrite start.place (address + BitVec.ofNat 64 i) 1 := by
  rcases allowed with stack | output
  · obtain ⟨word, cell⟩ := containedAt (entry.valid start.place.stack (by simp)) stack small
    exact ⟨word, Or.inl cell⟩
  · have good := entry.valid start.place.output (by simp)
    have extent := entry.outputSize
    have valid : start.place.outputWord.valid := by
      unfold Region.valid at good ⊢
      change start.place.output.base.toNat + 8 ≤ 2 ^ 64
      omega
    obtain ⟨word, cell⟩ := containedAt valid output small
    exact ⟨word, Or.inr cell⟩

theorem PermissionsAgree.write64 {before current : Memory} (rights : PermissionsAgree before current)
    (dest value : Addr) : PermissionsAgree before (current.write64 dest value) :=
  ⟨fun a n original => write64_keeps_readable _ _ _ _ _ (rights.1 a n original),
    fun a n => (write64_canWrite _ _ _ _ _).trans (rights.2.1 a n),
    fun a n => (write64_canExec _ _ _ _ _).trans (rights.2.2 a n)⟩

def Cursor.write {start : Invocation} (entry : Entry start) (cursor : Cursor start)
    {final : RegisterMachine} {v : CPU} {dest value : Addr}
    (allowed : PermittedWrite start.place dest 8) (registers : RegistersAgree final v)
    (same : SystemRegistersAgree cursor.machine final) (ram : RAMAgrees (cursor.memory.write64 dest value) final)
    (frame : ∀ a : Nat, (a < dest.toNat ∨ dest.toNat + 8 ≤ a) → final.mem.get? a = cursor.machine.mem.get? a) :
    Cursor start := by
  have unchanged (a : Addr) (outside : ¬PermittedWrite start.place a 1) :
      ∀ i < 8, a ≠ dest + BitVec.ofNat 64 i := by
    intro i small equal
    exact outside (equal.symm ▸ (byteOfWrite entry allowed small).2)
  refine ⟨final, v, cursor.memory.write64 dest value, registers, ram, cursor.system.trans same,
    cursor.permissions.write64 dest value,
    fun a outside => (write64_cells_outside _ _ _ _ (unchanged a outside)).trans (cursor.cells a outside), ?_⟩
  intro a outside
  apply (frame a.toNat ?_).trans (cursor.raw a outside)
  by_cases before : a.toNat < dest.toNat
  · exact Or.inl before
  by_cases after : dest.toNat + 8 ≤ a.toNat
  · exact Or.inr after
  have small : a.toNat - dest.toNat < 8 := by omega
  have projection := (byteOfWrite entry allowed small).1
  exfalso
  apply unchanged a outside _ small
  apply BitVec.eq_of_toNat_eq
  rw [projection]
  omega

end Snappy.GetUncompressedLength.RISCV64

import SnappyProofs.Uncompress.RISCV64Invocation
import SnappyProofs.GetUncompressedLength.RISCV64Cursor

noncomputable section

namespace Snappy.Uncompress.RISCV64

open LeanRV64D LeanRV64D.Functions SnappyProofs.RISCV64Scalar
open Snappy.Crc32c.RISCV64 (DecodeProfile LoadedSite Site)
open Snappy.ReadLength.RISCV64 (Region separatedPoint containsOffset)
open Snappy.GetUncompressedLength.RISCV64 (containedAt PermissionsAgree)
open SnappyProofs.ARM64Memory

theorem stackWithin {start : Invocation} (entry : Entry start) {offset width : Nat}
    (limit : offset + width ≤ 112) (positive : 0 < width) : start.place.stack.contains (start.place.stackAt offset) width := by
  apply containsOffset entry.stackValid _ positive
  simpa only [entry.stackSize] using limit

theorem stackAt_add (p : Placement) (a b : Nat) : p.stackAt a + BitVec.ofNat 64 b = p.stackAt (a + b) := by
  simp [Placement.stackAt, BitVec.ofNat_add, BitVec.add_assoc]

theorem regionReadonly {start : Invocation} (entry : Entry start) {r : Region}
    (listed : r ∈ [wrapperCode start.place.code, readerCode start.place.code, decoderCode start.place.code,
      start.place.header, start.place.input]) {a : Addr} (inside : r.contains a 1) :
    ¬Writable start.place a 1 := by
  intro conflict
  have stackApart := entry.stackSeparate r (List.mem_append_left [start.place.outputRegion] listed)
  rcases conflict with stack | output
  · exact separatedPoint stackApart stack inside
  · exact separatedPoint (entry.outputSeparate r listed) output inside

theorem cursorExecutable {start : Invocation} (entry : Entry start) (cursor : Cursor start) :
    CodeCells start.place start.memory cursor.memory := by
  intro a either
  rcases either with wrapper | reader | decoder
  · exact cursor.cells a (regionReadonly entry (by simp) wrapper)
  · exact cursor.cells a (regionReadonly entry (by simp) reader)
  · exact cursor.cells a (regionReadonly entry (by simp) decoder)

theorem cursorProfile {start : Invocation} (entry : Entry start) (cursor : Cursor start) : DecodeProfile cursor.machine := by
  refine ⟨?_, ?_, ?_⟩
  · exact (cursor.system .misa (by unfold IsSystemRegister; decide +kernel)).trans entry.decode.misaValue
  · exact (cursor.system .cur_privilege (by unfold IsSystemRegister; decide +kernel)).trans entry.decode.privilege
  · exact (cursor.system .mseccfg (by unfold IsSystemRegister; decide +kernel)).trans entry.decode.security

theorem cursorBare {start : Invocation} (entry : Entry start) (cursor : Cursor start) : BareMachine cursor.machine := by
  obtain ⟨saved, holds, machine⟩ := entry.bare.status
  exact ⟨(cursorProfile entry cursor).privilege, saved,
    (cursor.system .mstatus (by unfold IsSystemRegister; decide +kernel)).trans holds, machine⟩

theorem cursorKeepsImage {start : Invocation} (entry : Entry start) (cursor : Cursor start)
    (site : Site) (known : site ∈ sites) : LoadedSite cursor.memory (start.place.code + BitVec.ofNat 64 site.1) site := by
  have former := entry.wrapperImage site known
  have size := siteFits site known
  have bytes (width : Nat) (bound : site.1 + width ≤ 140) (i : Nat) (small : i < width) :
      cursor.memory.cells (start.place.code + BitVec.ofNat 64 site.1 + BitVec.ofNat 64 i) =
        start.memory.cells (start.place.code + BitVec.ofNat 64 site.1 + BitVec.ofNat 64 i) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    apply cursorExecutable entry cursor
    exact Or.inl (containsOffset entry.geometry.wrapper (by change site.1 + i + 1 ≤ 140; omega) (by decide))
  show (match site.2.1 with
    | .compressed word => cursor.memory.read16 (start.place.code + BitVec.ofNat 64 site.1) = word
    | .base word => cursor.memory.read32 (start.place.code + BitVec.ofNat 64 site.1) = word)
  change (match site.2.1 with
    | .compressed word => start.memory.read16 (start.place.code + BitVec.ofNat 64 site.1) = word
    | .base word => start.memory.read32 (start.place.code + BitVec.ofNat 64 site.1) = word) at former
  cases encoded : site.2.1 with
  | compressed word =>
    rw [encoded] at former size
    change site.1 + 2 ≤ 140 at size
    have low := bytes 2 (by omega) 0 (by decide)
    have high := bytes 2 (by omega) 1 (by decide)
    have unchanged : cursor.memory.read16 (start.place.code + BitVec.ofNat 64 site.1) =
        start.memory.read16 (start.place.code + BitVec.ofNat 64 site.1) := by
      simp only [Arm64.Memory.read16, Arm64.Memory.read8, low, high]
    exact unchanged.trans former
  | base word =>
    rw [encoded] at former size
    change site.1 + 4 ≤ 140 at size
    have low := bytes 4 (by omega) 0 (by decide)
    have middle := bytes 4 (by omega) 1 (by decide)
    have third := bytes 4 (by omega) 2 (by decide)
    have high := bytes 4 (by omega) 3 (by decide)
    have unchanged : cursor.memory.read32 (start.place.code + BitVec.ofNat 64 site.1) =
        start.memory.read32 (start.place.code + BitVec.ofNat 64 site.1) := by
      simp only [Arm64.Memory.read32, Arm64.Memory.read8, low, middle, third, high]
    exact unchanged.trans former

theorem siteEven {site : Site} (known : site ∈ sites) : site.1 % 2 = 0 := by
  have table : ∀ row ∈ sites, row.1 % 2 = 0 := by decide +kernel
  exact table site known

theorem cursorRetires {start : Invocation} (entry : Entry start) (cursor : Cursor start)
    {site : Site} (located : siteAt site.1 = some site) (pc : cursor.cpu.pc = start.place.code + BitVec.ofNat 64 site.1)
    (aligned : Sail.BitVec.access cursor.cpu.pc 0 = 0#1) {final : RegisterMachine}
    (step : (retireScalar site.2.1.bytes.length site.2.2).run cursor.machine = .ok true final) :
    Step start.place.code (observed cursor.cpu site) cursor.machine final := by
  have known := List.mem_of_find?_eq_some located
  have bound := siteFits site known
  have positive : 0 < site.2.1.bytes.length := by
    cases site.2.1
    · change 0 < 2; decide
    · change 0 < 4; decide
  have physical := entry.grants.outer cursor.machine cursor.memory site.1 cursor.system
    cursor.permissions cursor.ram (by omega) (siteEven known)
  have loaded := cursorKeepsImage entry cursor site known
  rw [← pc] at physical loaded
  exact .wrapper (checked_wrapper located cursor.registers pc loaded aligned (cursorProfile entry cursor)
    (cursorBare entry cursor) cursor.ram physical step rfl)

def Cursor.advance {start : Invocation} (cursor : Cursor start) {final : RegisterMachine} {v : CPU}
    (registers : RegistersAgree final v) (same : SystemRegistersAgree cursor.machine final)
    (unchanged : final.mem = cursor.machine.mem) (abi : Keeps cursor.cpu v) : Cursor start :=
  ⟨final, v, cursor.memory, registers, by intro a mapped; rw [unchanged]; exact cursor.ram a mapped,
    cursor.system.trans same, cursor.permissions, cursor.cells, fun r saved => (abi r saved).trans (cursor.abi r saved), by intro a out; rw [unchanged]; exact cursor.raw a out⟩

theorem byteOfWrite {start : Invocation} (entry : Entry start) {address : Addr}
    (allowed : Writable start.place address 8) {i : Nat} (small : i < 8) :
    (address + BitVec.ofNat 64 i).toNat = address.toNat + i ∧
      Writable start.place (address + BitVec.ofNat 64 i) 1 := by
  rcases allowed with stack | output
  · obtain ⟨word, cell⟩ := containedAt entry.stackValid stack small
    exact ⟨word, .inl cell⟩
  · obtain ⟨word, cell⟩ := containedAt entry.outputValid output small
    exact ⟨word, .inr cell⟩

def Cursor.write {start : Invocation} (entry : Entry start) (cursor : Cursor start)
    {final : RegisterMachine} {v : CPU} {dest value : Addr}
    (allowed : Writable start.place dest 8) (registers : RegistersAgree final v)
    (same : SystemRegistersAgree cursor.machine final) (ram : RAMAgrees (cursor.memory.write64 dest value) final)
    (frame : ∀ a : Nat, (a < dest.toNat ∨ dest.toNat + 8 ≤ a) → final.mem.get? a = cursor.machine.mem.get? a)
    (abi : Keeps cursor.cpu v) :
    Cursor start := by
  have unchanged (a : Addr) (outside : ¬Writable start.place a 1) :
      ∀ i < 8, a ≠ dest + BitVec.ofNat 64 i := by
    intro i small equal
    exact outside (equal.symm ▸ (byteOfWrite entry allowed small).2)
  refine ⟨final, v, cursor.memory.write64 dest value, registers, ram, cursor.system.trans same,
    cursor.permissions.write64 dest value,
    fun a outside => (write64_cells_outside _ _ _ _ (unchanged a outside)).trans (cursor.cells a outside), fun r saved => (abi r saved).trans (cursor.abi r saved), ?_⟩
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

end Snappy.Uncompress.RISCV64

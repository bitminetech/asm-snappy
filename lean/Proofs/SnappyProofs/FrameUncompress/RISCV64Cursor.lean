import SnappyProofs.FrameUncompress.RISCV64Deterministic
import SnappyProofs.GetUncompressedLength.RISCV64Cursor
import SnappyProofs.ReadLength.RISCV64Alignment

noncomputable section

namespace Snappy.FrameUncompress.RISCV64

open LeanRV64D LeanRV64D.Functions SnappyProofs.RISCV64Scalar SnappyProofs.ARM64Memory
open Snappy.Crc32c.RISCV64 (DecodeProfile LoadedSite Site)
open Snappy.ReadLength.RISCV64 (Region separatedPoint containsOffset pcEven_offset)
open Snappy.GetUncompressedLength.RISCV64 (PermissionsAgree containedAt)

structure Cursor (start : Invocation) where
  machine : RegisterMachine
  cpu : CPU
  memory : Memory
  registers : RegistersAgree machine cpu
  ram : RAMAgrees memory machine
  system : SystemRegistersAgree start.machine machine
  permissions : PermissionsAgree start.memory memory
  cells : ∀ a, ¬Within start.place.mutable a 1 → memory.cells a = start.memory.cells a
  raw : ∀ a, ¬Within start.place.mutable a 1 → machine.mem.get? a.toNat = start.machine.mem.get? a.toNat

def initialCursor {start : Invocation} (entry : Entry start) : Cursor start :=
  ⟨start.machine, start.view, start.memory, entry.registers, entry.ram, fun _ _ => rfl,
    ⟨fun _ _ h => h, fun _ _ => rfl, fun _ _ => rfl⟩, fun _ _ => rfl, fun _ _ => rfl⟩

theorem Cursor.grantsStable {start : Invocation} (cursor : Cursor start) :
    PermissionsAgree start.memory cursor.memory :=
  cursor.permissions

theorem Cursor.readable {start : Invocation} (cursor : Cursor start) (address : Addr) (length : Nat)
    (before : start.memory.canRead address length = true) : cursor.memory.canRead address length = true :=
  cursor.permissions.1 address length before

theorem entryMutable {start : Invocation} (entry : Entry start) {region : Region} (member : region ∈ start.place.mutable) :
    region.valid := entry.mapped region (List.mem_append_right _ member)

theorem entryExecutable {start : Invocation} (entry : Entry start) {region : Region}
    (member : region ∈ start.place.executable) : region.valid :=
  entry.mapped region (List.mem_append_left _ (List.mem_append_left _ member))

theorem wrapperValid {start : Invocation} (entry : Entry start) : start.place.wrapperCode.valid := by
  have larger := entryExecutable entry (region := ⟨start.place.code, 500⟩) (by simp [Placement.executable])
  change start.place.code.toNat + 500 ≤ 2 ^ 64 at larger
  change start.place.code.toNat + 498 ≤ 2 ^ 64
  omega

theorem Cursor.profile {start : Invocation} (cursor : Cursor start) (entry : Entry start) : DecodeProfile cursor.machine :=
  ⟨(cursor.system .misa (by unfold IsSystemRegister; decide +kernel)).trans entry.decode.misaValue,
    (cursor.system .cur_privilege (by unfold IsSystemRegister; decide +kernel)).trans entry.decode.privilege,
    (cursor.system .mseccfg (by unfold IsSystemRegister; decide +kernel)).trans entry.decode.security⟩

theorem Cursor.bare {start : Invocation} (cursor : Cursor start) (entry : Entry start) : BareMachine cursor.machine := by
  obtain ⟨saved, holds, machine⟩ := entry.bare.status
  exact ⟨(cursor.profile entry).privilege, saved,
    (cursor.system .mstatus (by unfold IsSystemRegister; decide +kernel)).trans holds, machine⟩

def Cursor.readOnly {start : Invocation} (cursor : Cursor start) {m : RegisterMachine} {cpu : CPU}
    (regs : RegistersAgree m cpu) (system : SystemRegistersAgree cursor.machine m) (memory : m.mem = cursor.machine.mem) :
    Cursor start := ⟨m, cpu, cursor.memory, regs, (by intro a mapped; rw [memory]; exact cursor.ram a mapped),
      cursor.system.trans system, cursor.permissions, cursor.cells,
      (by intro a outside; rw [memory]; exact cursor.raw a outside)⟩

def Cursor.storeWord {start : Invocation} (cursor : Cursor start) (entry : Entry start)
    {m : RegisterMachine} {cpu : CPU} {address word : Addr} {region : Region}
    (own : region ∈ start.place.mutable) (slots : region.contains address 8) (regs : RegistersAgree m cpu)
    (ram : RAMAgrees (cursor.memory.write64 address word) m) (system : SystemRegistersAgree cursor.machine m)
    (physical : ∀ a : Nat, a < address.toNat ∨ address.toNat + 8 ≤ a → m.mem.get? a = cursor.machine.mem.get? a) : Cursor start where
  machine := m
  cpu := cpu
  memory := cursor.memory.write64 address word
  registers := regs
  ram := ram
  system := cursor.system.trans system
  permissions := cursor.permissions.write64 _ _
  cells a outside := by
    refine (write64_cells_outside _ _ _ _ ?_).trans (cursor.cells a outside)
    intro i inside same
    have loc := (containedAt (entryMutable entry own) slots inside).2
    exact outside ⟨region, own, same.symm ▸ loc⟩
  raw a outside := by
    apply Eq.trans (physical a.toNat _) (cursor.raw a outside)
    by_cases far : a.toNat < address.toNat ∨ address.toNat + 8 ≤ a.toNat
    · exact far
    · have range : address.toNat ≤ a.toNat ∧ a.toNat < address.toNat + 8 := by omega
      let lane := a.toNat - address.toNat
      have small : lane < 8 := by unfold lane; omega
      have contained := containedAt (entryMutable entry own) slots small
      have same : a = address + BitVec.ofNat 64 lane := BitVec.eq_of_toNat_eq (by rw [contained.1]; unfold lane; omega)
      exact False.elim (outside ⟨region, own, same.symm ▸ contained.2⟩)

private theorem wrapperCell {start : Invocation} (entry : Entry start) (cursor : Cursor start) {a : Addr}
    (within : start.place.wrapperCode.contains a 1) : cursor.memory.cells a = start.memory.cells a := by
  apply cursor.cells
  rintro ⟨region, member, owned⟩
  let execute : Region := ⟨start.place.code, 500⟩
  have listed : execute ∈ start.place.executable ++ start.place.borrowed := by simp [execute, Placement.executable]
  have covered : execute.contains a 1 := by
    change start.place.code.toNat ≤ a.toNat ∧ a.toNat + 1 ≤ start.place.code.toNat + 498 at within
    exact ⟨within.1, by change _ ≤ start.place.code.toNat + 500; have := within.2; omega⟩
  exact separatedPoint (entry.writeSeparate region member execute listed) owned covered

theorem Cursor.image {start : Invocation} (cursor : Cursor start) (entry : Entry start)
    {site : Site} (member : site ∈ sites) : LoadedSite cursor.memory (start.place.code + BitVec.ofNat 64 site.offset) site := by
  have loaded := entry.wrapperImage site member
  have bound := siteFits site member
  let pc := start.place.code + BitVec.ofNat 64 site.offset
  have preserved (n : Nat) (fits : site.offset + n ≤ 498) (i : Nat) (small : i < n) :
      cursor.memory.cells (pc + BitVec.ofNat 64 i) = start.memory.cells (pc + BitVec.ofNat 64 i) := by
    apply wrapperCell entry cursor
    rw [show pc = start.place.code + BitVec.ofNat 64 site.offset from rfl, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact containsOffset (wrapperValid entry) (by change site.offset + i + 1 ≤ 498; omega) (by decide)
  change LoadedSite _ pc site
  change LoadedSite _ pc site at loaded
  unfold LoadedSite at loaded ⊢
  cases encoding : site.encoding with
  | compressed word =>
    rw [encoding] at loaded bound
    change site.offset + 2 ≤ 498 at bound
    have first := preserved 2 bound 0 (by decide)
    have second := preserved 2 bound 1 (by decide)
    have stable : cursor.memory.read16 pc = start.memory.read16 pc := by
      simp only [Arm64.Memory.read16, Arm64.Memory.read8, first, second]
    exact stable.trans loaded
  | base word =>
    rw [encoding] at loaded bound
    change site.offset + 4 ≤ 498 at bound
    exact (read32_eq_of_cells _ _ pc (preserved 4 bound)).trans loaded

theorem offsetEven {start : Invocation} (entry : Entry start) {offset : Nat} (even : offset % 2 = 0) :
    Sail.BitVec.access (start.place.code + BitVec.ofNat 64 offset) 0 = 0#1 := by
  have aligned := entry.codeAlign
  apply pcEven_offset (by omega : start.place.code.toNat % 2 = 0)
  rw [BitVec.toNat_ofNat, Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 2 ^ 64), even]

theorem Cursor.retire {start : Invocation} (cursor : Cursor start) (entry : Entry start) {site : Site}
    (known : siteAt site.offset = some site) (pc : cursor.cpu.pc = start.place.code + BitVec.ofNat 64 site.offset)
    (aligned : Sail.BitVec.access cursor.cpu.pc 0 = 0#1) {m : RegisterMachine}
    (step : (retireScalar site.encoding.bytes.length site.instruction).run cursor.machine = .ok true m) :
    Retires start.place.code (wrapperObserved cursor.cpu site) cursor.machine m := by
  have member := List.mem_of_find?_eq_some known
  have fits := siteFits site member
  have width : 0 < site.encoding.bytes.length := by
    cases site.encoding
    · change 0 < 2; decide
    · change 0 < 4; decide
  have inside : Within start.place.codeRegions cursor.cpu.pc 1 := by
    rw [pc]
    exact ⟨start.place.wrapperCode, by simp [Placement.codeRegions],
      containsOffset (wrapperValid entry) (by change site.offset + 1 ≤ 498; omega) (by decide)⟩
  have physical := entry.grants.fetch cursor.machine cursor.memory cursor.cpu.pc cursor.system cursor.grantsStable cursor.ram inside aligned
  have image := cursor.image entry member
  rw [← pc] at image
  exact retireWrapper known cursor.registers pc image aligned (cursor.profile entry) (cursor.bare entry) cursor.ram physical step

end Snappy.FrameUncompress.RISCV64

import SnappyProofs.CompressBlock.RISCV64Linked
import SnappyProofs.Compress.RISCV64Encoder
import SnappyProofs.ReadLength.RISCV64Alignment
import SnappyProofs.GetUncompressedLength.RISCV64Cursor

noncomputable section

namespace Snappy.CompressBlock.RISCV64

open LeanRV64D LeanRV64D.Functions SnappyProofs.RISCV64Scalar
open Snappy.Crc32c.RISCV64 (DecodeProfile LoadedSite Site)
open Snappy.ReadLength.RISCV64 (Region Access Event containsOffset separatedPoint pcEven_offset instructionFetch)
open Snappy.GetUncompressedLength.RISCV64 (PermissionsAgree containedAt)
open SnappyProofs.ARM64Memory
open Snappy.Compress.RISCV64.Encoder

def image : Image := (sites, 1058)

def siteAt (offset : Nat) : Option Site := sites.find? (fun row => row.offset == offset)

theorem Path.append {code : Addr} {first rest : List Event} {m n final : RegisterMachine}
    (head : Path image code first m n) (tail : Path image code rest n final) :
    Path image code (first ++ rest) m final := by
  induction head with
  | done _ => exact tail
  | next step _ ih => exact .next step (ih tail)

def ScopedHistory (start : Call) (final : RegisterMachine) : Prop :=
  ∃ trace : List Event, Path image start.code trace start.machine final ∧
    ∀ event ∈ trace, ∀ access ∈ event, Within image start access

theorem ScopedHistory.extend {start : Call} {before after : RegisterMachine} {event : Event}
    (prior : ScopedHistory start before) (step : Retirement image start.code event before after)
    (scope : ∀ access ∈ event, Within image start access) : ScopedHistory start after := by
  obtain ⟨trace, ran, within⟩ := prior
  refine ⟨trace ++ [event], Path.append ran (.next step (.done _)), ?_⟩
  intro item listed
  rcases List.mem_append.mp listed with already | current
  · exact within item already
  · obtain rfl := List.mem_singleton.mp current
    exact scope

structure Cursor (start : Call) where
  machine : RegisterMachine
  cpu : CPU
  memory : Memory
  registers : RegistersAgree machine cpu
  ram : RAMAgrees memory machine
  system : SystemRegistersAgree start.machine machine
  permissions : PermissionsAgree start.memory memory
  cells : ∀ a, ¬Writable start a 1 → memory.cells a = start.memory.cells a
  raw : ∀ a, ¬Writable start a 1 → machine.mem.get? a.toNat = start.machine.mem.get? a.toNat
  history : ScopedHistory start machine

def startCursor {start : Call} (entry : Entry image start) : Cursor start :=
  ⟨start.machine, start.view, start.memory, entry.registers, entry.ram,
    fun _ _ => rfl, ⟨fun _ _ h => h, fun _ _ => rfl, fun _ _ => rfl⟩, fun _ _ => rfl, fun _ _ => rfl, ⟨[], .done _, by simp⟩⟩

theorem Cursor.profile {start : Call} (c : Cursor start) (entry : Entry image start) :
    DecodeProfile c.machine := by
  refine ⟨?_, ?_, ?_⟩
  · exact (c.system .misa (by unfold IsSystemRegister; decide +kernel)).trans entry.decode.misaValue
  · exact (c.system .cur_privilege (by unfold IsSystemRegister; decide +kernel)).trans entry.decode.privilege
  · exact (c.system .mseccfg (by unfold IsSystemRegister; decide +kernel)).trans entry.decode.security

theorem Cursor.bare {start : Call} (c : Cursor start) (entry : Entry image start) :
    BareMachine c.machine := by
  obtain ⟨saved, holds, machine⟩ := entry.bare.status
  exact ⟨(c.profile entry).privilege, saved,
    (c.system .mstatus (by unfold IsSystemRegister; decide +kernel)).trans holds, machine⟩

theorem Cursor.readonlyCell {start : Call} (c : Cursor start) (entry : Entry image start)
    {region : Region} (listed : region ∈ [image.region start.code, start.spanRegion, start.inputRegion])
    {addr : Addr} (inside : region.contains addr 1) : c.memory.cells addr = start.memory.cells addr := by
  apply c.cells
  intro conflict
  rcases conflict with cursor | table | output | frame
  · exact separatedPoint (entry.separate _ (by simp) _ listed) cursor inside
  · exact separatedPoint (entry.separate _ (by simp) _ listed) table inside
  · exact separatedPoint (entry.separate _ (by simp) _ listed) output inside
  · exact separatedPoint (entry.separate _ (by simp) _ listed) frame inside

theorem site_fits {site : Site} (member : site ∈ sites) :
    site.offset % 2 = 0 ∧ site.offset + site.encoding.bytes.length ≤ 1056 :=
  of_decide_eq_true (List.all_eq_true.mp sites_fit _ (List.mem_map_of_mem member))

theorem Cursor.keepsImage {start : Call} (c : Cursor start) (entry : Entry image start)
    (site : Site) (member : site ∈ sites) :
    LoadedSite c.memory (start.code + BitVec.ofNat 64 site.offset) site := by
  have originally := entry.exec site member
  have size := (site_fits member).2
  have cells (width : Nat) (bound : site.offset + width ≤ 1056) (i : Nat) (small : i < width) :
      c.memory.cells (start.code + BitVec.ofNat 64 site.offset + BitVec.ofNat 64 i) =
        start.memory.cells (start.code + BitVec.ofNat 64 site.offset + BitVec.ofNat 64 i) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    apply c.readonlyCell entry (region := image.region start.code) (by simp)
    have valid : (image.region start.code).valid := entry.regions _ (by simp)
    apply containsOffset valid _ (by decide)
    change site.offset + i + 1 ≤ 1058
    omega
  unfold LoadedSite at originally ⊢
  cases shape : site.encoding with
  | compressed word =>
    rw [shape] at size originally
    change site.offset + 2 ≤ 1056 at size
    have low := cells 2 size 0 (by decide)
    have high := cells 2 size 1 (by decide)
    have unchanged : c.memory.read16 (start.code + BitVec.ofNat 64 site.offset) =
        start.memory.read16 (start.code + BitVec.ofNat 64 site.offset) := by
      simp only [Arm64.Memory.read16, Arm64.Memory.read8, low, high]
    exact unchanged.trans originally
  | base word =>
    rw [shape] at size originally
    change site.offset + 4 ≤ 1056 at size
    have low := cells 4 size 0 (by decide)
    have middle := cells 4 size 1 (by decide)
    have third := cells 4 size 2 (by decide)
    have high := cells 4 size 3 (by decide)
    have unchanged : c.memory.read32 (start.code + BitVec.ofNat 64 site.offset) =
        start.memory.read32 (start.code + BitVec.ofNat 64 site.offset) := by
      simp only [Arm64.Memory.read32, Arm64.Memory.read8, low, middle, third, high]
    exact unchanged.trans originally

def observed (cpu : CPU) (site : Site) : Event :=
  instructionFetch cpu.pc site.encoding.bytes.length ++ data cpu site.instruction

def DataScoped (start : Call) (cpu : CPU) (site : Site) : Prop :=
  ∀ access ∈ data cpu site.instruction, Within image start access

theorem scopeDataEmpty {start : Call} {cpu : CPU} {site : Site}
    (empty : data cpu site.instruction = []) : DataScoped start cpu site := by
  simp [DataScoped, empty]

theorem scopeDataRead {start : Call} {cpu : CPU} {site : Site} {address : Addr} {width : Nat}
    (event : data cpu site.instruction = [⟨.read, address, width⟩]) (allowed : Readable start address width) :
    DataScoped start cpu site := by
  intro access member
  rw [event] at member
  obtain rfl := List.mem_singleton.mp member
  exact allowed

theorem scopeDataWrite {start : Call} {cpu : CPU} {site : Site} {address : Addr} {width : Nat}
    (event : data cpu site.instruction = [⟨.write, address, width⟩]) (allowed : Writable start address width) :
    DataScoped start cpu site := by
  intro access member
  rw [event] at member
  obtain rfl := List.mem_singleton.mp member
  exact allowed

theorem Cursor.observedScope {start : Call} (c : Cursor start) (entry : Entry image start)
    {site : Site} (located : siteAt site.offset = some site)
    (pc : c.cpu.pc = start.code + BitVec.ofNat 64 site.offset) (permissions : DataScoped start c.cpu site) :
    ∀ access ∈ observed c.cpu site, Within image start access := by
  have member : site ∈ sites := List.mem_of_find?_eq_some located
  have size := (site_fits member).2
  have width : 2 ≤ site.encoding.bytes.length := by
    cases shape : site.encoding
    · change 2 ≤ 2; decide
    · change 2 ≤ 4; decide
  have valid := entry.regions (image.region start.code) (by simp)
  have word : (image.region start.code).contains c.cpu.pc 4 := by
    rw [pc]
    exact containsOffset valid (by change site.offset + 4 ≤ 1058; omega) (by decide)
  have half : (image.region start.code).contains c.cpu.pc 2 := by
    rw [pc]
    exact containsOffset valid (by change site.offset + 2 ≤ 1058; omega) (by decide)
  have following : (image.region start.code).contains (c.cpu.pc + 2#64) 2 := by
    rw [pc, BitVec.add_assoc]
    change (image.region start.code).contains (start.code + (BitVec.ofNat 64 site.offset + BitVec.ofNat 64 2)) 2
    rw [BitVec.ofNat_add_ofNat]
    exact containsOffset valid (by change site.offset + 2 + 2 ≤ 1058; omega) (by decide)
  intro access listed
  rcases List.mem_append.mp listed with fetch | readWrite
  · unfold instructionFetch at fetch
    split at fetch
    · obtain rfl := List.mem_singleton.mp fetch
      exact word
    · split at fetch
      · obtain rfl := List.mem_singleton.mp fetch
        exact half
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at fetch
        rcases fetch with rfl | rfl
        · exact half
        · exact following
  · exact permissions access readWrite

theorem Cursor.retire {start : Call} (c : Cursor start) (entry : Entry image start)
    {site : Site} (located : siteAt site.offset = some site)
    (pc : c.cpu.pc = start.code + BitVec.ofNat 64 site.offset) {final : RegisterMachine}
    (step : (retireScalar site.encoding.bytes.length site.instruction).run c.machine = .ok true final) :
    Retirement image start.code (observed c.cpu site) c.machine final := by
  have member : site ∈ sites := List.mem_of_find?_eq_some located
  have ⟨offsetEven, size⟩ := site_fits member
  have even : start.code.toNat % 2 = 0 := by have aligned := entry.codeAlign; omega
  have lower : c.cpu.pc.toNat % 2 = 0 := by
    rw [pc, BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 2 ^ 64), Nat.add_mod, even,
      Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 2 ^ 64), offsetEven]
  have halfAligned : Sail.BitVec.access c.cpu.pc 0 = 0#1 := by
    rw [pc]
    apply pcEven_offset even
    rw [BitVec.toNat_ofNat, Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 2 ^ 64), offsetEven]
  have extent : (image.region start.code).contains c.cpu.pc 2 := by
    rw [pc]
    apply containsOffset (entry.regions _ (by simp)) _ (by decide)
    change site.offset + 2 ≤ 1058
    omega
  have grants := entry.grants.fetch c.machine c.memory c.cpu.pc c.system c.permissions c.ram extent lower
  have loaded := c.keepsImage entry site member
  rw [← pc] at loaded
  exact ⟨c.cpu, site, located, c.registers, pc,
    retire_loaded_site c.machine final c.memory c.cpu.pc member loaded c.registers.pc halfAligned
      (c.profile entry) (c.bare entry) c.ram grants step, rfl⟩

def Cursor.advance {start : Call} (c : Cursor start) {final : RegisterMachine} {view : CPU}
    (regs : RegistersAgree final view) (same : SystemRegistersAgree c.machine final)
    (unchanged : final.mem = c.machine.mem) (history : ScopedHistory start final) : Cursor start :=
  ⟨final, view, c.memory, regs, by intro a mapped; rw [unchanged]; exact c.ram a mapped,
    c.system.trans same, c.permissions, c.cells, by intro a out; rw [unchanged]; exact c.raw a out, history⟩

theorem byteOfWrite {start : Call} (entry : Entry image start) {address : Addr} {width i : Nat}
    (allowed : Writable start address width) (small : i < width) :
    (address + BitVec.ofNat 64 i).toNat = address.toNat + i ∧
      Writable start (address + BitVec.ofNat 64 i) 1 := by
  rcases allowed with cursor | table | output | frame
  · obtain ⟨sum, cell⟩ := containedAt (entry.regions _ (by simp)) cursor small
    exact ⟨sum, .inl cell⟩
  · obtain ⟨sum, cell⟩ := containedAt (entry.regions _ (by simp)) table small
    exact ⟨sum, .inr (.inl cell)⟩
  · obtain ⟨sum, cell⟩ := containedAt (entry.regions _ (by simp)) output small
    exact ⟨sum, .inr (.inr (.inl cell))⟩
  · obtain ⟨sum, cell⟩ := containedAt (entry.regions _ (by simp)) frame small
    exact ⟨sum, .inr (.inr (.inr cell))⟩

def Cursor.write64 {start : Call} (entry : Entry image start) (c : Cursor start)
    {final : RegisterMachine} {view : CPU} {dest value : Addr}
    (allowed : Writable start dest 8) (registers : RegistersAgree final view)
    (same : SystemRegistersAgree c.machine final) (ram : RAMAgrees (c.memory.write64 dest value) final)
    (frame : ∀ a : Nat, (a < dest.toNat ∨ dest.toNat + 8 ≤ a) → final.mem.get? a = c.machine.mem.get? a)
    (history : ScopedHistory start final) :
    Cursor start := by
  have unchanged (a : Addr) (outside : ¬Writable start a 1) :
      ∀ i < 8, a ≠ dest + BitVec.ofNat 64 i := by
    intro i small equal
    exact outside (equal.symm ▸ (byteOfWrite entry allowed small).2)
  refine ⟨final, view, c.memory.write64 dest value, registers, ram, c.system.trans same,
    c.permissions.write64 dest value,
    fun a outside => (write64_cells_outside _ _ _ _ (unchanged a outside)).trans (c.cells a outside), ?_, history⟩
  intro a outside
  apply (frame a.toNat ?_).trans (c.raw a outside)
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

end Snappy.CompressBlock.RISCV64

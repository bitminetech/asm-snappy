import SnappyProofs.Compress.RISCV64Invocation
import SnappyProofs.GetUncompressedLength.RISCV64Cursor
import SnappyProofs.ReadLength.RISCV64Alignment
import SnappyProofs.RISCV64Path

noncomputable section

namespace Snappy.Compress.RISCV64

open LeanRV64D LeanRV64D.Functions SnappyProofs.RISCV64Scalar
open Snappy.Crc32c.RISCV64 (DecodeProfile LoadedSite Site)
open Snappy.ReadLength.RISCV64 (Region Event containsOffset instructionFetch pcEven_offset)
open Snappy.GetUncompressedLength.RISCV64 (containedAt PermissionsAgree byteOffsetNat)
open SnappyProofs.ARM64Memory

structure Cursor (start : Invocation) where
  machine : RegisterMachine
  cpu : CPU
  memory : Memory
  registers : RegistersAgree machine cpu
  ram : RAMAgrees memory machine
  system : SystemRegistersAgree start.machine machine
  permissions : PermissionsAgree start.memory memory
  cells : ∀ a, ¬Writable start.place a 1 → memory.cells a = start.memory.cells a
  raw : ∀ a, ¬Writable start.place a 1 → machine.mem.get? a.toNat = start.machine.mem.get? a.toNat

def startCursor {image : Encoder.Image} {start : Invocation} (entry : Entry image start) : Cursor start :=
  ⟨start.machine, start.view, start.memory, entry.registers, entry.ram, fun _ _ => rfl,
    ⟨fun _ _ h => h, fun _ _ => rfl, fun _ _ => rfl⟩, fun _ _ => rfl, fun _ _ => rfl⟩

def Cursor.advance {start : Invocation} (cur : Cursor start) {final : RegisterMachine} {v : CPU}
    (registers : RegistersAgree final v) (same : SystemRegistersAgree cur.machine final)
    (unchanged : final.mem = cur.machine.mem) : Cursor start :=
  ⟨final, v, cur.memory, registers, by intro a mapped; rw [unchanged]; exact cur.ram a mapped,
    cur.system.trans same, cur.permissions, cur.cells, by intro a out; rw [unchanged]; exact cur.raw a out⟩

theorem cursorProfile {image : Encoder.Image} {start : Invocation} (entry : Entry image start)
    (cur : Cursor start) : DecodeProfile cur.machine := by
  refine ⟨?_, ?_, ?_⟩
  · exact (cur.system .misa (by unfold IsSystemRegister; decide +kernel)).trans entry.decode.misaValue
  · exact (cur.system .cur_privilege (by unfold IsSystemRegister; decide +kernel)).trans entry.decode.privilege
  · exact (cur.system .mseccfg (by unfold IsSystemRegister; decide +kernel)).trans entry.decode.security

def siteAt (offset : Nat) : Option Site := sites.find? fun row => row.1 == offset

def observed (cpu : CPU) (site : Site) : Event :=
  instructionFetch cpu.pc site.2.1.bytes.length ++ Encoder.data cpu site.2.2

theorem evenPC {image : Encoder.Image} {start : Invocation} (entry : Entry image start)
    {addr : Addr} {offset : Nat} (pc : addr = start.place.code + BitVec.ofNat 64 offset)
    (even : offset % 2 = 0) : Sail.BitVec.access addr 0 = 0#1 := by
  rw [pc]
  have aligned := entry.alignment.1
  have baseEven : start.place.code.toNat % 2 = 0 := by omega
  apply pcEven_offset baseEven
  rw [BitVec.toNat_ofNat, Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 2 ^ 64), even]

theorem siteEven {site : Site} (known : site ∈ sites) : site.1 % 2 = 0 := by
  have table : ∀ row ∈ sites, row.1 % 2 = 0 := by decide +kernel
  exact table site known

theorem wrapperListed {start : Invocation} {image : Encoder.Image} :
    start.place.wrapperCode ∈ start.place.executable image := by
  simp [Placement.executable]

theorem cursorExecutable {start : Invocation} {image : Encoder.Image} (entry : Entry image start)
    (cur : Cursor start) {region : Region} (listed : region ∈ start.place.executable image) {a : Addr}
    (within : region.contains a 1) : cur.memory.cells a = start.memory.cells a :=
  cur.cells a fun conflict => (entry.fixed a conflict).2 region listed within

theorem cursorKeepsImage {start : Invocation} {image : Encoder.Image} (entry : Entry image start)
    (cur : Cursor start) (site : Site) (known : site ∈ sites) :
    LoadedSite cur.memory (start.place.code + BitVec.ofNat 64 site.1) site := by
  have former := entry.wrapperLoaded site known
  have valid := entry.valid _ (List.mem_append_left _ (wrapperListed (start := start) (image := image)))
  have size := siteFits site known
  have bytes (width : Nat) (bound : site.1 + width ≤ 218) (i : Nat) (small : i < width) :
      cur.memory.cells (start.place.code + BitVec.ofNat 64 site.1 + BitVec.ofNat 64 i) =
        start.memory.cells (start.place.code + BitVec.ofNat 64 site.1 + BitVec.ofNat 64 i) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact cursorExecutable entry cur wrapperListed
      (containsOffset valid (by change site.1 + i + 1 ≤ 220; omega) (by decide))
  show (match site.2.1 with
    | .compressed word => cur.memory.read16 (start.place.code + BitVec.ofNat 64 site.1) = word
    | .base word => cur.memory.read32 (start.place.code + BitVec.ofNat 64 site.1) = word)
  change (match site.2.1 with
    | .compressed word => start.memory.read16 (start.place.code + BitVec.ofNat 64 site.1) = word
    | .base word => start.memory.read32 (start.place.code + BitVec.ofNat 64 site.1) = word) at former
  cases encoded : site.2.1 with
  | compressed word =>
    rw [encoded] at former size
    change site.1 + 2 ≤ 218 at size
    exact (show cur.memory.read16 _ = start.memory.read16 _ by
      simp only [Arm64.Memory.read16, Arm64.Memory.read8, bytes 2 size 0 (by decide),
        bytes 2 size 1 (by decide)]).trans former
  | base word =>
    rw [encoded] at former size
    change site.1 + 4 ≤ 218 at size
    exact (show cur.memory.read32 _ = start.memory.read32 _ by
      simp only [Arm64.Memory.read32, Arm64.Memory.read8, bytes 4 size 0 (by decide),
        bytes 4 size 1 (by decide), bytes 4 size 2 (by decide), bytes 4 size 3 (by decide)]).trans former

theorem cursorRetires {start : Invocation} {image : Encoder.Image} (entry : Entry image start)
    (cur : Cursor start) {site : Site} (located : siteAt site.1 = some site)
    (pc : cur.cpu.pc = start.place.code + BitVec.ofNat 64 site.1) {final : RegisterMachine}
    (retired : (retireScalar site.2.1.bytes.length site.2.2).run cur.machine = .ok true final) :
    Encoder.Retirement wrapperImage start.place.code (observed cur.cpu site) cur.machine final := by
  have known := List.mem_of_find?_eq_some located
  have valid := entry.valid _ (List.mem_append_left _ (wrapperListed (start := start) (image := image)))
  have bound := wrapperImage_wellFormed.2 site known
  have size := siteFits site known
  have width : 2 ≤ site.2.1.bytes.length := by cases site.2.1 <;> first | exact (by decide : 2 ≤ 2) | exact (by decide : 2 ≤ 4)
  have within := containsOffset valid (by change site.1 + 2 ≤ 220; omega) (by decide : 0 < 2)
  have aligned := evenPC entry pc (siteEven known)
  have even : cur.cpu.pc.toNat % 2 = 0 := by
    rw [pc, BitVec.toNat_add, Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 2 ^ 64),
      Nat.add_mod, BitVec.toNat_ofNat, Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 2 ^ 64),
      siteEven known]
    have base := entry.alignment.1
    omega
  change start.place.wrapperCode.contains (start.place.code + BitVec.ofNat 64 site.1) 2 at within
  have loaded := cursorKeepsImage entry cur site known
  rw [← pc] at within loaded
  exact wrapper_retire located cur.registers pc loaded
    aligned (cursorProfile entry cur) (entry.bare.after cur.system) cur.ram
    (entry.grants.fetch _ _ _ cur.system wrapperListed _ within even) retired rfl

theorem stackGeometry {start : Invocation} {image : Encoder.Image} (entry : Entry image start) :
    (start.place.fullStack.base.toNat = start.place.stackBase.toNat - 96) ∧
    (start.place.stackBase.toNat + 112 ≤ 2 ^ 64) := by
  have valid := entry.valid start.place.fullStack (by simp)
  have below := entry.stackBefore
  have base : start.place.fullStack.base.toNat = start.place.stackBase.toNat - 96 := by
    exact BitVec.toNat_sub_of_le (by change 96 ≤ start.place.stackBase.toNat; exact below)
  refine ⟨base, ?_⟩
  change start.place.fullStack.base.toNat + 208 ≤ 2 ^ 64 at valid
  rw [base] at valid
  omega

theorem stackValid {start : Invocation} {image : Encoder.Image} (entry : Entry image start) :
    start.place.stack.valid := (stackGeometry entry).2

theorem stackWithin {start : Invocation} {image : Encoder.Image} (entry : Entry image start)
    {index width : Nat} (fits : index + width ≤ 112) (positive : 0 < width) :
    start.place.fullStack.contains (start.place.stackAt index) width := by
  have below := entry.stackBefore
  have ⟨base, top⟩ := stackGeometry entry
  have indexBound : index < start.place.stack.size := by change index < 112; omega
  unfold Placement.stackAt
  change start.place.fullStack.contains (start.place.stack.base + BitVec.ofNat 64 index) width
  unfold Region.contains
  rw [base, byteOffsetNat (stackValid entry) indexBound]
  change start.place.stackBase.toNat - 96 ≤ start.place.stackBase.toNat + index ∧
    start.place.stackBase.toNat + index + width ≤ start.place.stackBase.toNat - 96 + 208
  omega

def Cursor.write64 {start : Invocation} (cur : Cursor start)
    {final : RegisterMachine} {v : CPU} {destination value : Addr}
    (allowed : ∀ i < 8, (destination + BitVec.ofNat 64 i).toNat = destination.toNat + i ∧
      Writable start.place (destination + BitVec.ofNat 64 i) 1)
    (registers : RegistersAgree final v) (same : SystemRegistersAgree cur.machine final)
    (ram : RAMAgrees (cur.memory.write64 destination value) final)
    (frame : ∀ a : Nat, (a < destination.toNat ∨ destination.toNat + 8 ≤ a) →
      final.mem.get? a = cur.machine.mem.get? a) : Cursor start := by
  have unchanged (a : Addr) (outside : ¬Writable start.place a 1) :
      ∀ i < 8, a ≠ destination + BitVec.ofNat 64 i := by
    intro i small equal
    exact outside (equal.symm ▸ (allowed i small).2)
  refine ⟨final, v, cur.memory.write64 destination value, registers, ram, cur.system.trans same,
    cur.permissions.write64 destination value,
    fun a outside => (write64_cells_outside _ _ _ _ (unchanged a outside)).trans (cur.cells a outside),
    ?_⟩
  intro a outside
  apply (frame a.toNat ?_).trans (cur.raw a outside)
  by_cases before : a.toNat < destination.toNat
  · exact Or.inl before
  by_cases after : destination.toNat + 8 ≤ a.toNat
  · exact Or.inr after
  have small : a.toNat - destination.toNat < 8 := by omega
  exfalso
  apply unchanged a outside _ small
  apply BitVec.eq_of_toNat_eq
  rw [(allowed _ small).1]
  omega

theorem Cursor.stackByte {start : Invocation} {image : Encoder.Image} (entry : Entry image start)
    {destination : Addr} (allowed : start.place.fullStack.contains destination 8) :
    ∀ i < 8, (destination + BitVec.ofNat 64 i).toNat = destination.toNat + i ∧
      Writable start.place (destination + BitVec.ofNat 64 i) 1 := by
  intro i small
  obtain ⟨sum, byte⟩ := containedAt (entry.valid start.place.fullStack (by simp)) allowed small
  exact ⟨sum, .inl byte⟩

end Snappy.Compress.RISCV64

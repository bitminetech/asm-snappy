import SnappyProofs.UncompressBlock.RISCV64Entry
import SnappyProofs.ReadLength.RISCV64ImageFrame
import SnappyProofs.ReadLength.RISCV64Alignment

noncomputable section

namespace Snappy.UncompressBlock.RISCV64

open LeanRV64D LeanRV64D.Functions SnappyProofs.RISCV64Scalar
open Snappy.Crc32c.RISCV64 (DecodeProfile LoadedSite Site)
open Snappy.ReadLength.RISCV64 (containsOffset separatedPoint pcEven_offset)
open SnappyProofs.ARM64Memory (write8_perm allPerm_eq)

theorem Entry.readOnly {call : Invocation} (entry : Entry call) {region : Snappy.ReadLength.RISCV64.Region}
    (belongs : region ∈ [codeRegion call.place.code, call.place.sourceHeader, call.place.outputHeader, call.place.source])
    {address : Addr} (inside : region.contains address 1) : ¬PermittedWrite call.place address 1 :=
  fun owned => separatedPoint (entry.separated region belongs) owned inside

theorem Live.read8_eq {call : Invocation} {current : View} (alive : Live call current)
    (address : Addr) (outside : ¬PermittedWrite call.place address 1) :
    current.memory.read8 address = call.start.memory.read8 address := by
  simp only [Arm64.Memory.read8, alive.cells address outside]

theorem Live.profile {call : Invocation} {current : View} (entry : Entry call)
    (alive : Live call current) : DecodeProfile current.machine := by
  refine ⟨?_, ?_, ?_⟩
  · exact (alive.system .misa (by unfold IsSystemRegister; decide +kernel)).trans entry.decode.misaValue
  · exact (alive.system .cur_privilege (by unfold IsSystemRegister; decide +kernel)).trans entry.decode.privilege
  · exact (alive.system .mseccfg (by unfold IsSystemRegister; decide +kernel)).trans entry.decode.security

theorem Live.bare {call : Invocation} {current : View} (entry : Entry call)
    (alive : Live call current) : BareMachine current.machine := by
  obtain ⟨saved, holds, machine⟩ := entry.bare.status
  exact ⟨(alive.profile entry).privilege, saved,
    (alive.system .mstatus (by unfold IsSystemRegister; decide +kernel)).trans holds, machine⟩

theorem Live.loaded {call : Invocation} {current : View} (entry : Entry call) (alive : Live call current)
    (site : Site) (known : site ∈ sites) : LoadedSite current.memory (call.place.code + BitVec.ofNat 64 site.1) site := by
  have original := entry.image site known
  have bounds := siteFits site known
  have code (width : Nat) (bound : site.1 + width ≤ 304) (lane : Nat) (inside : lane < width) :
      current.memory.cells (call.place.code + BitVec.ofNat 64 site.1 + BitVec.ofNat 64 lane) =
        call.start.memory.cells (call.place.code + BitVec.ofNat 64 site.1 + BitVec.ofNat 64 lane) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    apply alive.cells
    apply entry.readOnly (region := codeRegion call.place.code) (by simp)
    exact containsOffset entry.codeValid (by change site.1 + lane + 1 ≤ 304; omega) (by decide)
  show (match site.2.1 with
    | .compressed word => current.memory.read16 (call.place.code + BitVec.ofNat 64 site.1) = word
    | .base word => current.memory.read32 (call.place.code + BitVec.ofNat 64 site.1) = word)
  change (match site.2.1 with
    | .compressed word => call.start.memory.read16 (call.place.code + BitVec.ofNat 64 site.1) = word
    | .base word => call.start.memory.read32 (call.place.code + BitVec.ofNat 64 site.1) = word) at original
  cases encoding : site.2.1 with
  | compressed word =>
    rw [encoding] at original bounds
    change site.1 + 2 ≤ 302 at bounds
    have low := code 2 (by omega) 0 (by decide)
    have high := code 2 (by omega) 1 (by decide)
    have same : current.memory.read16 (call.place.code + BitVec.ofNat 64 site.1) =
        call.start.memory.read16 (call.place.code + BitVec.ofNat 64 site.1) := by
      simp only [Arm64.Memory.read16, Arm64.Memory.read8, low, high]
    exact same.trans original
  | base word =>
    rw [encoding] at original bounds
    change site.1 + 4 ≤ 302 at bounds
    have low := code 4 (by omega) 0 (by decide)
    have second := code 4 (by omega) 1 (by decide)
    have third := code 4 (by omega) 2 (by decide)
    have high := code 4 (by omega) 3 (by decide)
    have same : current.memory.read32 (call.place.code + BitVec.ofNat 64 site.1) =
        call.start.memory.read32 (call.place.code + BitVec.ofNat 64 site.1) := by
      simp only [Arm64.Memory.read32, Arm64.Memory.read8, low, second, third, high]
    exact same.trans original

private theorem all_even : sites.all (fun site => decide (site.1 % 2 = 0)) = true := by
  decide +kernel

theorem siteEven {site : Site} (located : siteAt site.1 = some site) : site.1 % 2 = 0 :=
  of_decide_eq_true (List.all_eq_true.mp all_even site (List.mem_of_find?_eq_some located))

theorem evenAt {call : Invocation} (entry : Entry call) {address : Addr} {offset : Nat}
    (pc : address = call.place.code + BitVec.ofNat 64 offset) (offsetEven : offset % 2 = 0) :
    Sail.BitVec.access address 0 = 0#1 := by
  rw [pc]
  have aligned := entry.codeAlignment
  have baseEven : call.place.code.toNat % 2 = 0 := by omega
  apply pcEven_offset baseEven
  rw [BitVec.toNat_ofNat, Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 2 ^ 64), offsetEven]

theorem Live.retired {call : Invocation} {current : View} {final : RegisterMachine} {site : Site}
    (entry : Entry call) (alive : Live call current) (located : siteAt site.1 = some site)
    (pc : current.registers.pc = call.place.code + BitVec.ofNat 64 site.1)
    (step : (retireScalar site.2.1.bytes.length site.2.2).run current.machine = .ok true final) :
    Retirement call.place.code (observed current.registers site) current.machine final := by
  have boundary := siteEven located
  have loaded := alive.loaded entry site (List.mem_of_find?_eq_some located)
  have allowed := entry.grants.fetch current.machine current.memory site.1 alive.system alive.permissions
    alive.ram (site_offset_lt located) boundary
  exact Retirement.checked located pc (pc.symm ▸ loaded) alive.registers (evenAt entry pc boundary)
    (alive.profile entry) (alive.bare entry) alive.ram (pc.symm ▸ allowed) step

theorem Live.readOnly {call : Invocation} {current : View} {final : RegisterMachine} {registers : CPU}
    (alive : Live call current) (agree : RegistersAgree final registers)
    (system : SystemRegistersAgree current.machine final) (mem : final.mem = current.machine.mem) :
    Live call ⟨final, registers, current.memory⟩ := by
  refine ⟨agree, ?_, alive.system.trans system, alive.permissions, alive.cells, ?_⟩
  · intro address mapped
    change final.mem.get? address.toNat = _
    rw [mem]
    exact alive.ram address mapped
  · intro address outside
    change final.mem.get? address.toNat = _
    rw [mem]
    exact alive.raw address outside

private theorem write8_keeps_read (memory : Memory) (destination address : Addr) (value : BitVec 8)
    (width : Nat) (readable : memory.canRead address width = true) :
    (memory.write8 destination value).canRead address width = true := by
  unfold Arm64.Memory.canRead at readable ⊢
  rw [Bool.and_eq_true] at readable ⊢
  obtain ⟨permissions, lazy⟩ := readable
  refine ⟨(allPerm_eq (fun a => write8_perm memory destination a value) _ _ _).trans permissions, ?_⟩
  clear permissions
  induction width generalizing address with
  | zero => rfl
  | succ width ih =>
    simp only [Arm64.Memory.allNoLazyFree, Bool.and_eq_true] at lazy ⊢
    refine ⟨?_, ih _ lazy.2⟩
    by_cases same : address = destination
    · subst address
      cases cell : memory.rawPerm destination <;>
        simp [Arm64.Memory.isLazyFree, Arm64.Memory.write8, cell]
    · simpa [Arm64.Memory.isLazyFree, Arm64.Memory.write8, same] using lazy.1

theorem Live.wroteByte {call : Invocation} {current : View} {final : RegisterMachine} {registers : CPU}
    {destination : Addr} {byte : BitVec 8}
    (alive : Live call current) (owned : PermittedWrite call.place destination 1)
    (agree : RegistersAgree final registers) (system : SystemRegistersAgree current.machine final)
    (ram : RAMAgrees (current.memory.write8 destination byte) final)
    (frame : ∀ a : Nat, a < destination.toNat ∨ destination.toNat + 1 ≤ a →
      final.mem.get? a = current.machine.mem.get? a) :
    Live call ⟨final, registers, current.memory.write8 destination byte⟩ := by
  refine ⟨agree, ram, alive.system.trans system, ?_, ?_, ?_⟩
  · exact ⟨fun a n readable => write8_keeps_read _ _ _ _ _ (alive.permissions.1 a n readable),
      fun a n => (allPerm_eq (fun a => write8_perm current.memory destination a byte) _ _ _).trans
        (alive.permissions.2.1 a n),
      fun a n => (allPerm_eq (fun a => write8_perm current.memory destination a byte) _ _ _).trans
        (alive.permissions.2.2 a n)⟩
  · intro address outside
    have other : address ≠ destination := fun equal => outside (equal.symm ▸ owned)
    simp [Arm64.Memory.write8, other, alive.cells address outside]
  · intro address outside
    have other : address.toNat ≠ destination.toNat :=
      fun equal => outside (BitVec.eq_of_toNat_eq equal ▸ owned)
    exact (frame _ (by omega)).trans (alive.raw address outside)

end Snappy.UncompressBlock.RISCV64

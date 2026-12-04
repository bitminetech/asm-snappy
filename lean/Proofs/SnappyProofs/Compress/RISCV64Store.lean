import SnappyProofs.Compress.RISCV64Registers
import SnappyProofs.ReadLength.RISCV64Data

noncomputable section

namespace Snappy.Compress.RISCV64

open LeanRV64D LeanRV64D.Functions SnappyProofs.RISCV64Scalar
open Snappy.Crc32c.RISCV64 (Site)
open Snappy.GetUncompressedLength.RISCV64 (PermissionsAgree)
open Snappy.ReadLength.RISCV64 (Event storeRun seeded)
open SnappyProofs.ARM64Memory

def Cursor.write8 {start : Invocation} (cur : Cursor start)
    {final : RegisterMachine} {v : CPU} {destination : Addr} {value : BitVec 8}
    (allowed : Writable start.place destination 1)
    (registers : RegistersAgree final v) (same : SystemRegistersAgree cur.machine final)
    (ram : RAMAgrees (cur.memory.write8 destination value) final)
    (frame : ∀ i : Nat, (i < destination.toNat ∨ destination.toNat + 1 ≤ i) →
      final.mem.get? i = cur.machine.mem.get? i) : Cursor start := by
  have perms : PermissionsAgree start.memory (cur.memory.write8 destination value) := by
    refine ⟨fun a n h => write8_preserves_readability cur.memory destination a value n (cur.permissions.1 a n h),
      ?_, ?_⟩
    · intro a n
      unfold Arm64.Memory.canWrite
      rw [allPerm_eq (fun addr => write8_perm _ _ addr _)]
      exact cur.permissions.2.1 a n
    · intro a n
      unfold Arm64.Memory.canExec
      rw [allPerm_eq (fun addr => write8_perm _ _ addr _)]
      exact cur.permissions.2.2 a n
  have unchanged (a : Addr) (outside : ¬Writable start.place a 1) : a ≠ destination :=
    fun same => outside (same.symm ▸ allowed)
  refine ⟨final, v, cur.memory.write8 destination value, registers, ram, cur.system.trans same,
    perms, ?_, ?_⟩
  · intro a outside
    have separated := unchanged a outside
    simpa [Arm64.Memory.write8, separated] using cur.cells a outside
  · intro a outside
    have different : a.toNat ≠ destination.toNat :=
      fun eq => unchanged a outside (BitVec.eq_of_toNat_eq eq)
    exact (frame a.toNat (by omega)).trans (cur.raw a outside)

theorem store8At {start : Invocation} {raw : Encoder.Image} (entry : Entry raw start) (cur : Cursor start)
    {site : Site} (located : siteAt site.1 = some site)
    (pc : cur.cpu.pc = start.place.code + BitVec.ofNat 64 site.1)
    (base src : Reg) (imm : BitVec 12)
    (form : site.2.1.bytes.length = 4 ∧ site.2.2 = .STORE (imm, .Regidx src, .Regidx base, 1))
    (granted : Writable start.place (cur.cpu.reg base + imm.signExtend 64) 1) :
    ∃ after : Cursor start, Encoder.Retirement wrapperImage start.place.code
      (observed cur.cpu site) cur.machine after.machine ∧ after.cpu = cur.cpu.advance 4 ∧
      after.memory = cur.memory.write8 (cur.cpu.reg base + imm.signExtend 64) ((cur.cpu.reg src).setWidth 8) := by
  let destination := cur.cpu.reg base + imm.signExtend 64
  have stable := cur.system.trans (SystemRegistersAgree.setNextPC cur.machine (cur.cpu.advance 4).pc)
  have grant := entry.grants.write (seeded cur.machine cur.cpu 4) cur.memory destination 1 stable
    cur.permissions granted (.inl rfl)
  obtain ⟨m, decoded, regs, ram, sys, frame⟩ :=
    storeRun cur.machine cur.cpu cur.memory cur.registers cur.ram .byte base src imm site.2.2 4
      (.inl ⟨rfl, form.2⟩) grant
  let dest := cur.write8 granted regs sys ram frame
  obtain ⟨next, ran, stops⟩ := decoded
  have retired : (retireScalar site.2.1.bytes.length site.2.2).run cur.machine = .ok true dest.machine := by
    rw [form.1]
    change (retireScalar 4 site.2.2).run cur.machine = .ok true m
    rwa [← stops]
  exact ⟨dest, cursorRetires entry cur located pc retired, rfl, rfl⟩

theorem store64At {start : Invocation} {raw : Encoder.Image} (entry : Entry raw start) (cur : Cursor start)
    {site : Site} (located : siteAt site.1 = some site)
    (pc : cur.cpu.pc = start.place.code + BitVec.ofNat 64 site.1)
    (base src : Reg) (imm : BitVec 12)
    (form : site.2.1.bytes.length = 4 ∧ site.2.2 = .STORE (imm, .Regidx src, .Regidx base, 8))
    (granted : Writable start.place (cur.cpu.reg base + imm.signExtend 64) 8)
    (aligned : (cur.cpu.reg base + imm.signExtend 64).toNat % 8 = 0)
    (bytes : ∀ i < 8,
      (cur.cpu.reg base + imm.signExtend 64 + BitVec.ofNat 64 i).toNat =
        (cur.cpu.reg base + imm.signExtend 64).toNat + i ∧
      Writable start.place (cur.cpu.reg base + imm.signExtend 64 + BitVec.ofNat 64 i) 1) :
    ∃ after : Cursor start, Encoder.Retirement wrapperImage start.place.code
      (observed cur.cpu site) cur.machine after.machine ∧ after.cpu = cur.cpu.advance 4 ∧
      after.memory = cur.memory.write64 (cur.cpu.reg base + imm.signExtend 64) (cur.cpu.reg src) := by
  let destination := cur.cpu.reg base + imm.signExtend 64
  have stable := cur.system.trans (SystemRegistersAgree.setNextPC cur.machine (cur.cpu.advance 4).pc)
  have grant := entry.grants.write (seeded cur.machine cur.cpu 4) cur.memory destination 8 stable
    cur.permissions granted (.inr ⟨.inr (.inr rfl), aligned⟩)
  obtain ⟨m, decoded, regs, ram, sys, frame⟩ :=
    storeRun cur.machine cur.cpu cur.memory cur.registers cur.ram .double base src imm site.2.2 4
      (.inl ⟨rfl, form.2⟩) grant
  let dest := cur.write64 bytes regs sys ram frame
  obtain ⟨next, ran, stops⟩ := decoded
  have retired : (retireScalar site.2.1.bytes.length site.2.2).run cur.machine = .ok true dest.machine := by
    rw [form.1]
    change (retireScalar 4 site.2.2).run cur.machine = .ok true m
    rwa [← stops]
  exact ⟨dest, cursorRetires entry cur located pc retired, rfl, rfl⟩

end Snappy.Compress.RISCV64

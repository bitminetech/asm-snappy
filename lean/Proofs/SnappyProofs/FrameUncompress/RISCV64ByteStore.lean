import SnappyProofs.FrameUncompress.RISCV64LocalRows
import SnappyProofs.ReadLength.RISCV64Data

noncomputable section

namespace Snappy.FrameUncompress.RISCV64

open LeanRV64D LeanRV64D.Functions SnappyProofs.RISCV64Scalar SnappyProofs.ARM64Memory
open Snappy.ReadLength.RISCV64 (Region site StoreFrame storeRun seeded)

def Cursor.storeByte {start : Invocation} (before : Cursor start) {after : RegisterMachine} {cpu : CPU}
    {address : Addr} {byte : BitVec 8}
    (owns : Within start.place.mutable address 1) (regs : RegistersAgree after cpu)
    (system : SystemRegistersAgree before.machine after)
    (ram : RAMAgrees (before.memory.write8 address byte) after)
    (frame : StoreFrame before.machine after address 1) : Cursor start where
  machine := after
  cpu := cpu
  memory := before.memory.write8 address byte
  registers := regs
  ram := ram
  system := before.system.trans system
  permissions :=
    ⟨fun a n h => write8_preserves_readability _ _ _ _ n (before.readable a n h),
     fun a n => (allPerm_eq (fun x => write8_perm _ _ x _) _ a n).trans (before.permissions.2.1 a n),
     fun a n => (allPerm_eq (fun x => write8_perm _ _ x _) _ a n).trans (before.permissions.2.2 a n)⟩
  cells a outside := by
    have other : a ≠ address := fun eq => outside (eq.symm ▸ owns)
    simp [Arm64.Memory.write8, other, before.cells a outside]
  raw a outside := by
    have other : a.toNat ≠ address.toNat := fun eq => outside (BitVec.eq_of_toNat_eq eq ▸ owns)
    exact (frame _ (by omega)).trans (before.raw a outside)

theorem byteStoreRow {start : Invocation} (entry : Entry start) (before : Cursor start)
    {offset : Nat} (base source : Reg) (imm : BitVec 12)
    (row : AtRow offset 4 (.STORE (imm, .Regidx source, .Regidx base, 1)))
    (pc : before.cpu.pc = start.place.code + BitVec.ofNat 64 offset) (even : offset % 2 = 0)
    (address : Addr) (addr : before.cpu.reg base + imm.signExtend 64 = address)
    (owns : Within start.place.mutable address 1) :
    ∃ after : Cursor start, Retires start.place.code (site start.place.code offset 4 [⟨.write, address, 1⟩])
      before.machine after.machine ∧ after.cpu = before.cpu.advance 4 ∧
      after.memory = before.memory.write8 address ((before.cpu.reg source).setWidth 8) := by
  have stable := before.system.trans (SystemRegistersAgree.setNextPC before.machine (before.cpu.advance 4).pc)
  have authority := entry.grants.write (seeded before.machine before.cpu 4) before.memory address 1 stable
    before.grantsStable owns (.inl rfl)
  rw [← addr] at authority
  obtain ⟨finished, ⟨middle, retired, last⟩, regs, ram, system, frame⟩ :=
    storeRun before.machine before.cpu before.memory before.registers before.ram .byte base source imm _ 4
      (.inl ⟨rfl, rfl⟩) authority
  subst middle
  change RAMAgrees (before.memory.write8 (before.cpu.reg base + imm.signExtend 64)
    ((before.cpu.reg source).setWidth 8)) finished at ram
  change StoreFrame before.machine finished (before.cpu.reg base + imm.signExtend 64) 1 at frame
  rw [addr] at ram frame
  let next := before.storeByte owns regs system ram frame
  have actual : (retireScalar (localRow offset).encoding.bytes.length (localRow offset).instruction).run before.machine =
      .ok true next.machine := by rwa [row.widthEq, row.instructionEq]
  have pcAt : before.cpu.pc = start.place.code + BitVec.ofNat 64 (localRow offset).offset := by rwa [row.offsetEq]
  have aligned := offsetEven entry even
  rw [← pc] at aligned
  have event := before.retire entry row.present pcAt aligned actual
  have relative : wrapperObserved before.cpu (localRow offset) = site start.place.code offset 4 [⟨.write, address, 1⟩] := by
    simp only [wrapperObserved, row.instructionEq, row.widthEq, pc, site]
    change Snappy.ReadLength.RISCV64.instructionFetch _ _ ++ [⟨.write, before.cpu.reg base + imm.signExtend 64, 1⟩] = _
    rw [addr]
  exact ⟨next, relative ▸ event, rfl, rfl⟩

end Snappy.FrameUncompress.RISCV64

import SnappyProofs.FrameUncompress.RISCV64ByteStore

noncomputable section

namespace Snappy.FrameUncompress.RISCV64

open LeanRV64D LeanRV64D.Functions SnappyProofs.RISCV64Scalar
open Snappy.ReadLength.RISCV64 (Region site StoreFrame storeRun seeded)

theorem wordStoreRow {start : Invocation} (entry : Entry start) (before : Cursor start)
    {offset : Nat} (base source : Reg) (imm : BitVec 12)
    (row : AtRow offset 4 (.STORE (imm, .Regidx source, .Regidx base, 8)))
    (pc : before.cpu.pc = start.place.code + BitVec.ofNat 64 offset) (even : offset % 2 = 0)
    (address : Addr) (addr : before.cpu.reg base + imm.signExtend 64 = address)
    {region : Region} (owns : region ∈ start.place.mutable)
    (within : region.contains address 8) (alignedAddress : address.toNat % 8 = 0) :
    ∃ after : Cursor start, Retires start.place.code (site start.place.code offset 4 [⟨.write, address, 8⟩])
      before.machine after.machine ∧ after.cpu = before.cpu.advance 4 ∧
      after.memory = before.memory.write64 address (before.cpu.reg source) := by
  have stable := before.system.trans (SystemRegistersAgree.setNextPC before.machine (before.cpu.advance 4).pc)
  have authority := entry.grants.write (seeded before.machine before.cpu 4) before.memory address 8 stable
    before.grantsStable ⟨region, owns, within⟩ (.inr (.inr ⟨rfl, alignedAddress⟩))
  rw [← addr] at authority
  obtain ⟨finished, ⟨middle, retired, last⟩, regs, ram, system, frame⟩ :=
    storeRun before.machine before.cpu before.memory before.registers before.ram .double base source imm _ 4
      (.inl ⟨rfl, rfl⟩) authority
  subst middle
  change RAMAgrees (before.memory.write64 (before.cpu.reg base + imm.signExtend 64)
    (before.cpu.reg source)) finished at ram
  change StoreFrame before.machine finished (before.cpu.reg base + imm.signExtend 64) 8 at frame
  rw [addr] at ram frame
  let next := before.storeWord entry owns within regs ram system frame
  have actual : (retireScalar (localRow offset).encoding.bytes.length (localRow offset).instruction).run before.machine =
      .ok true next.machine := by rwa [row.widthEq, row.instructionEq]
  have pcAt : before.cpu.pc = start.place.code + BitVec.ofNat 64 (localRow offset).offset := by rwa [row.offsetEq]
  have aligned := offsetEven entry even
  rw [← pc] at aligned
  have event := before.retire entry row.present pcAt aligned actual
  have relative : wrapperObserved before.cpu (localRow offset) = site start.place.code offset 4 [⟨.write, address, 8⟩] := by
    simp only [wrapperObserved, row.instructionEq, row.widthEq, pc, site]
    change Snappy.ReadLength.RISCV64.instructionFetch _ _ ++ [⟨.write, before.cpu.reg base + imm.signExtend 64, 8⟩] = _
    rw [addr]
  exact ⟨next, relative ▸ event, rfl, rfl⟩

end Snappy.FrameUncompress.RISCV64

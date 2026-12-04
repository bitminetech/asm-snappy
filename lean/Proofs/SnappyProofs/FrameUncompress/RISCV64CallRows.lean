import SnappyProofs.FrameUncompress.RISCV64LocalRows
import SnappyProofs.GetUncompressedLength.RISCV64Call

noncomputable section

namespace Snappy.FrameUncompress.RISCV64

open LeanRV64D LeanRV64D.Functions SnappyProofs.RISCV64Scalar
open Snappy.ReadLength.RISCV64 (Region site)
open Snappy.GetUncompressedLength.RISCV64 (retireLinkedCall stackAddress retireStackStore savedStackMachine_frame)

theorem jalRow {start : Invocation} (entry : Entry start) (before : Cursor start) {offset : Nat}
    (displacement : BitVec 21) (row : AtRow offset 4 (.JAL (displacement, .Regidx 1)))
    (pc : before.cpu.pc = start.place.code + BitVec.ofNat 64 offset) (target : Addr)
    (lands : before.cpu.pc + displacement.signExtend 64 = target) (even : Sail.BitVec.access target 0 = 0#1) :
    ∃ after : Cursor start, Retires start.place.code (site start.place.code offset 4) before.machine after.machine ∧
      after.cpu = {before.cpu.put 1 (start.place.code + BitVec.ofNat 64 (offset + 4)) with pc := target} ∧
      after.memory = before.memory := by
  have aligned : Sail.BitVec.access (before.cpu.pc + displacement.signExtend 64) 0 = 0#1 := by rwa [lands]
  have profile := before.profile entry
  have ran := retireLinkedCall before.machine before.cpu before.registers displacement _ profile.misaValue
    (by decide +kernel) aligned
  obtain ⟨next, trace, view, memory⟩ := registerRow entry before row pc ran rfl
  have returnPC : (before.cpu.advance 4).pc = start.place.code + BitVec.ofNat 64 (offset + 4) :=
    advancedPC (offset := offset) (width := 4) pc rfl
  exact ⟨next, trace, by rw [view, lands, returnPC], memory⟩

theorem storeStackRow {start : Invocation} (entry : Entry start) (before : Cursor start)
    {offset : Nat} (slot : BitVec 6) (source : Reg)
    (row : AtRow offset 2 (.C_SDSP (slot, .Regidx source)))
    (pc : before.cpu.pc = start.place.code + BitVec.ofNat 64 offset) (offsetEven : offset % 2 = 0)
    {region : Region} (grant : region ∈ start.place.mutable) (address : Addr)
    (stack : stackAddress before.cpu slot = address) (inside : region.contains address 8) (align : address.toNat % 8 = 0) :
    ∃ after : Cursor start, Retires start.place.code (site start.place.code offset 2 [⟨.write, address, 8⟩])
      before.machine after.machine ∧ after.cpu = before.cpu.advance 2 ∧
      after.memory = before.memory.write64 address (before.cpu.reg source) := by
  let seeded := setNextPC before.machine (before.cpu.advance 2).pc
  have mode := before.system.trans (SystemRegistersAgree.setNextPC before.machine (before.cpu.advance 2).pc)
  have authority := entry.grants.write seeded before.memory address 8 mode before.grantsStable ⟨_, grant, inside⟩
    (.inr (.inr ⟨rfl, align⟩))
  rw [← stack] at authority
  obtain ⟨ran, regs, mem, system⟩ := retireStackStore before.machine before.cpu before.memory before.registers
    before.ram slot source authority.bare ⟨authority.data, authority.physical, authority.ordinary⟩
  let next := before.storeWord entry grant (stack.symm ▸ inside) regs mem system
    (savedStackMachine_frame before.machine before.cpu slot source)
  have actual : (retireScalar (localRow offset).encoding.bytes.length (localRow offset).instruction).run before.machine =
      .ok true next.machine := by rwa [row.widthEq, row.instructionEq]
  have pcAt : before.cpu.pc = start.place.code + BitVec.ofNat 64 (localRow offset).offset := by rwa [row.offsetEq]
  have aligned := Snappy.FrameUncompress.RISCV64.offsetEven entry offsetEven
  rw [← pc] at aligned
  have retired := before.retire entry row.present pcAt aligned actual
  have events : wrapperObserved before.cpu (localRow offset) =
      site start.place.code offset 2 [⟨.write, address, 8⟩] := by
    simp only [wrapperObserved, row.widthEq, row.instructionEq, pc, site]
    change Snappy.ReadLength.RISCV64.instructionFetch _ _ ++ [⟨.write, stackAddress before.cpu slot, 8⟩] = _
    rw [stack]
  exact ⟨next, events ▸ retired, rfl, by change before.memory.write64 (stackAddress before.cpu slot) _ = _; rw [stack]⟩

end Snappy.FrameUncompress.RISCV64

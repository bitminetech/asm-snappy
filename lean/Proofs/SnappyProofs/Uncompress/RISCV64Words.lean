import SnappyProofs.Uncompress.RISCV64Setup
import SnappyProofs.GetUncompressedLength.RISCV64Publish

noncomputable section

namespace Snappy.Uncompress.RISCV64

open LeanRV64D LeanRV64D.Functions SnappyProofs.RISCV64Scalar
open Snappy.Crc32c.RISCV64 (Site)
open Snappy.ReadLength.RISCV64 (Event expands storeRun seeded StoreFrame)
open Snappy.GetUncompressedLength.RISCV64 (stackAddress retireStackLoad)

theorem loadStackAt {start : Invocation} (entry : Entry start) (cursor : Cursor start)
    {site : Site} (located : siteAt site.1 = some site) (pc : cursor.cpu.pc = start.place.code + BitVec.ofNat 64 site.1)
    (slot : Fin 14) (dst : Reg) (sp : cursor.cpu.reg 2 = start.place.stack.base)
    (encoding : site.2.1.bytes.length = 2 ∧ site.2.2 = .C_LDSP (BitVec.ofNat 6 slot.val, .Regidx dst))
    (scratch : ¬Untouched dst) :
    ∃ after : Cursor start, Step start.place.code
        (Snappy.ReadLength.RISCV64.site start.place.code site.1 2 [⟨.read, start.place.stackAt (8 * slot.val), 8⟩])
        cursor.machine after.machine ∧
      after.cpu = (cursor.cpu.put dst (cursor.memory.read64 (start.place.stackAt (8 * slot.val)))).advance 2 ∧
      after.memory = cursor.memory := by
  obtain ⟨address, owned, alignment⟩ := frameAddress entry slot sp
  let seed := setNextPC cursor.machine (cursor.cpu.advance 2).pc
  have stable := cursor.system.trans (SystemRegistersAgree.setNextPC cursor.machine (cursor.cpu.advance 2).pc)
  have grant := entry.grants.read seed cursor.memory (start.place.stackAt (8 * slot.val)) 8 stable cursor.permissions
    (Or.inr (Or.inr (Or.inl owned))) (Or.inr ⟨rfl, alignment⟩)
  rw [← address] at grant
  have ran := retireStackLoad cursor.machine cursor.cpu cursor.memory cursor.registers cursor.ram
    (BitVec.ofNat 6 slot.val) dst grant.bare ⟨grant.data, grant.physical, grant.ordinary, grant.accessible⟩
  have retire : RegisterRetires cursor.machine site.2.1.bytes.length site.2.2
      ((cursor.cpu.put dst (cursor.memory.read64 (stackAddress cursor.cpu (BitVec.ofNat 6 slot.val)))).advance 2) := by
    rw [encoding.1, encoding.2]
    exact ran
  obtain ⟨after, step, cpu, mem⟩ := advanceRegister entry cursor located pc retire (keepsWrite cursor.cpu dst _ scratch)
  have observedRead : observed cursor.cpu site = Snappy.ReadLength.RISCV64.site start.place.code site.1 2
      [⟨.read, start.place.stackAt (8 * slot.val), 8⟩] := by
    unfold observed Snappy.ReadLength.RISCV64.site
    rw [pc, encoding.1, encoding.2]
    change _ ++ ([⟨.read, stackAddress cursor.cpu (BitVec.ofNat 6 slot.val), 8⟩] : Event) = _
    rw [address]
  exact ⟨after, observedRead ▸ step, by rwa [address] at cpu, mem⟩

theorem storeWordAt {start : Invocation} (entry : Entry start) (cursor : Cursor start)
    {site : Site} (located : siteAt site.1 = some site)
    (pc : cursor.cpu.pc = start.place.code + BitVec.ofNat 64 site.1)
    (base src : Reg) (off : BitVec 12)
    (encoding : site.2.1.bytes.length = 4 ∧ site.2.2 = .STORE (off, .Regidx src, .Regidx base, 8))
    (owns : Writable start.place (cursor.cpu.reg base + off.signExtend 64) 8)
    (aligned : (cursor.cpu.reg base + off.signExtend 64).toNat % 8 = 0) :
    ∃ after : Cursor start, Step start.place.code (observed cursor.cpu site) cursor.machine after.machine ∧
      after.cpu = cursor.cpu.advance 4 ∧
      after.memory = cursor.memory.write64 (cursor.cpu.reg base + off.signExtend 64) (cursor.cpu.reg src) ∧
      StoreFrame cursor.machine after.machine (cursor.cpu.reg base + off.signExtend 64) 8 := by
  let dest := cursor.cpu.reg base + off.signExtend 64
  have stable := cursor.system.trans (SystemRegistersAgree.setNextPC cursor.machine (cursor.cpu.advance 4).pc)
  have grant := entry.grants.write (seeded cursor.machine cursor.cpu 4) cursor.memory dest 8 stable
    cursor.permissions owns (.inr ⟨rfl, aligned⟩)
  have form : expands site.2.2 (.STORE (off, .Regidx src, .Regidx base, 8)) 4 := .inl ⟨rfl, encoding.2⟩
  obtain ⟨machine, decoded, regs, ram, sys, frame⟩ :=
    storeRun cursor.machine cursor.cpu cursor.memory cursor.registers cursor.ram .double base src off site.2.2 4 form grant
  let after := cursor.write entry owns regs sys ram frame (fun _ _ => rfl)
  obtain ⟨next, ran, stops⟩ := decoded
  have retired : (retireScalar site.2.1.bytes.length site.2.2).run cursor.machine = .ok true after.machine := by
    rw [encoding.1]
    change (retireScalar 4 site.2.2).run cursor.machine = .ok true machine
    rwa [← stops]
  have step := cursorRetires entry cursor located pc (evenPC entry pc (siteEven (List.mem_of_find?_eq_some located))) retired
  exact ⟨after, step, rfl, rfl, frame⟩

end Snappy.Uncompress.RISCV64

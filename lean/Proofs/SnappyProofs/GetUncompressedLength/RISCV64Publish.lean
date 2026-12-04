import SnappyProofs.GetUncompressedLength.RISCV64Status

noncomputable section

namespace Snappy.GetUncompressedLength.RISCV64

open LeanRV64D LeanRV64D.Functions SnappyProofs.RISCV64Scalar
open Snappy.Crc32c.RISCV64 (Site)
open Snappy.ReadLength.RISCV64 (Event expands storeRun seeded)

theorem outputWordOwned (p : Placement) : p.outputWord.contains p.output.base 8 :=
  ⟨Nat.le_refl _, Nat.le_refl _⟩

theorem loadStackAt {start : Invocation} (entry : Entry start) (cursor : Cursor start)
    {site : Site} (located : siteAt site.1 = some site) (pc : cursor.cpu.pc = start.place.code + BitVec.ofNat 64 site.1)
    (slot : Fin 14) (dst : Reg) (sp : cursor.cpu.reg 2 = start.place.stack.base)
    (encoding : site.2.1.bytes.length = 2 ∧ site.2.2 = .C_LDSP (BitVec.ofNat 6 slot.val, .Regidx dst)) :
    ∃ after : Cursor start, Step start.place.code start.place.readerBase
        (Snappy.ReadLength.RISCV64.site start.place.code site.1 2 [⟨.read, start.place.stackAt (8 * slot.val), 8⟩])
        cursor.machine after.machine ∧
      after.cpu = (cursor.cpu.put dst (cursor.memory.read64 (start.place.stackAt (8 * slot.val)))).advance 2 ∧
      after.memory = cursor.memory := by
  obtain ⟨address, owned, alignment⟩ := frameAddress entry slot sp
  let seed := setNextPC cursor.machine (cursor.cpu.advance 2).pc
  have stable := cursor.system.trans (SystemRegistersAgree.setNextPC cursor.machine (cursor.cpu.advance 2).pc)
  have grant := entry.grants.read seed cursor.memory (start.place.stackAt (8 * slot.val)) 8 stable cursor.permissions
    (Or.inr (Or.inr owned)) (Or.inr ⟨rfl, alignment⟩)
  rw [← address] at grant
  have ran := retireStackLoad cursor.machine cursor.cpu cursor.memory cursor.registers cursor.ram
    (BitVec.ofNat 6 slot.val) dst grant.bare ⟨grant.data, grant.physical, grant.ordinary, grant.accessible⟩
  have retire : RegisterRetires cursor.machine site.2.1.bytes.length site.2.2
      ((cursor.cpu.put dst (cursor.memory.read64 (stackAddress cursor.cpu (BitVec.ofNat 6 slot.val)))).advance 2) := by
    rw [encoding.1, encoding.2]
    exact ran
  obtain ⟨after, step, cpu, mem⟩ := advanceRegister entry cursor located pc retire
  have observedRead : observed cursor.cpu site = Snappy.ReadLength.RISCV64.site start.place.code site.1 2
      [⟨.read, start.place.stackAt (8 * slot.val), 8⟩] := by
    unfold observed Snappy.ReadLength.RISCV64.site
    rw [pc, encoding.1, encoding.2]
    change _ ++ ([⟨.read, stackAddress cursor.cpu (BitVec.ofNat 6 slot.val), 8⟩] : Event) = _
    rw [address]
  exact ⟨after, observedRead ▸ step, by rwa [address] at cpu, mem⟩

theorem storeLengthAt {start : Invocation} (entry : Entry start) (cursor : Cursor start)
    (pc : cursor.cpu.pc = start.place.code + 48#64) (pointer : cursor.cpu.reg 9#5 = start.place.output.base) :
    ∃ after : Cursor start, Step start.place.code start.place.readerBase
        (Snappy.ReadLength.RISCV64.site start.place.code 48 4 [⟨.write, start.place.output.base, 8⟩])
        cursor.machine after.machine ∧ after.cpu = cursor.cpu.advance 4 ∧
      after.memory = cursor.memory.write64 start.place.output.base (cursor.cpu.reg 5#5) := by
  let site := reviewed 48
  let dest := cursor.cpu.reg 9#5 + (0 : BitVec 12).signExtend 64
  have located : siteAt site.1 = some site := rfl
  have address : dest = start.place.output.base := by simpa [dest] using pointer
  have owns : PermittedWrite start.place dest 8 := by rw [address]; exact Or.inr (outputWordOwned start.place)
  have aligned : dest.toNat % 8 = 0 := by rw [address]; exact entry.outputAlign
  have stable := cursor.system.trans (SystemRegistersAgree.setNextPC cursor.machine (cursor.cpu.advance 4).pc)
  have grant := entry.grants.write (seeded cursor.machine cursor.cpu 4) cursor.memory dest stable cursor.permissions owns aligned
  have form : expands site.2.2 (.STORE (0, .Regidx 5, .Regidx 9, 8)) 4 := Or.inl ⟨rfl, rfl⟩
  obtain ⟨machine, decoded, regs, ram, sys, frame⟩ := storeRun cursor.machine cursor.cpu cursor.memory cursor.registers
    cursor.ram .double 9 5 0 site.2.2 4 form grant
  let after := cursor.write entry owns regs sys ram frame
  obtain ⟨next, ran, stops⟩ := decoded
  have equal : next = machine := stops
  have retired : (retireScalar 4 site.2.2).run cursor.machine = .ok true after.machine := by
    change (retireScalar 4 site.2.2).run cursor.machine = .ok true machine
    rwa [← equal]
  have step := cursorRetires entry cursor located pc (evenPC entry pc (by decide)) retired
  have observedWrite : observed cursor.cpu site = Snappy.ReadLength.RISCV64.site start.place.code 48 4
      [⟨.write, start.place.output.base, 8⟩] := by
    unfold observed Snappy.ReadLength.RISCV64.site
    change Snappy.ReadLength.RISCV64.instructionFetch cursor.cpu.pc 4 ++ ([⟨.write, dest, 8⟩] : Event) = _
    rw [pc, address]
  exact ⟨after, observedWrite ▸ step, rfl, by change cursor.memory.write64 dest (cursor.cpu.reg 5#5) = _; rw [address]⟩

def publishTrace (p : Placement) (success : Bool) : List Event :=
  Snappy.ReadLength.RISCV64.site p.code 44 2 ::
    if success then
      [Snappy.ReadLength.RISCV64.site p.code 46 2 [⟨.read, p.stackAt 96, 8⟩],
       Snappy.ReadLength.RISCV64.site p.code 48 4 [⟨.write, p.output.base, 8⟩]]
    else []

def publishedMemory (start : Invocation) : Memory :=
  match SnappyReference.readLength start.place.bytes with
  | none => readerResultMemory start
  | some (n, _) => (readerResultMemory start).write64 start.place.output.base (BitVec.ofNat 64 n)

theorem publish {start : Invocation} (entry : Entry start) {ready cursor : Cursor start} {steps trace}
    (returned : ReaderReturned start ready cursor steps trace) :
    ∃ after : Cursor start,
      Path start.place.code start.place.readerBase
        (publishTrace start.place (SnappyReference.readLength start.place.bytes).isSome) cursor.machine after.machine ∧
      after.cpu.pc = start.place.code + 52#64 ∧ (∀ r : Reg, r ≠ 5#5 → after.cpu.reg r = cursor.cpu.reg r) ∧
      after.memory = publishedMemory start := by
  obtain ⟨tested, branch, testedCPU, testedMemory⟩ := wrapperStatus entry cursor returned.pc
  have testRegs (r : Reg) : tested.cpu.reg r = cursor.cpu.reg r := by rw [testedCPU]; rfl
  cases outcome : SnappyReference.readLength start.place.bytes with
  | none =>
    have fail : cursor.cpu.reg 10#5 ≠ 0#64 := by
      rw [show cursor.cpu.reg 10#5 = _ from returned.status, readerStatus, outcome]
      decide
    refine ⟨tested, ?_, ?_, fun r _ => testRegs r, ?_⟩
    · exact Path.step branch (Path.empty start.place.code start.place.readerBase tested.machine)
    · rw [testedCPU, ite_eq_right fail]
    · rw [testedMemory, returned.memory, publishedMemory, outcome]
  | some pair =>
    obtain ⟨n, used⟩ := pair
    have ok : cursor.cpu.reg 10#5 = 0#64 := by
      rw [show cursor.cpu.reg 10#5 = _ from returned.status, readerStatus, outcome]
      rfl
    let site := reviewed 46
    have testedPC : tested.cpu.pc = start.place.code + 46#64 := by rw [testedCPU, ite_eq_left ok]
    have sp : tested.cpu.reg 2 = start.place.stack.base := (testRegs _).trans returned.sp
    obtain ⟨loaded, read, loadCPU, loadMemory⟩ := loadStackAt entry tested (site := site) rfl testedPC 12 5#5 sp ⟨rfl, rfl⟩
    have loadedPC : loaded.cpu.pc = start.place.code + 48#64 := by simp [loadCPU, CPU.advance, CPU.put, testedPC, BitVec.add_assoc]
    have loadedRegs (r : Reg) (neq : r ≠ 5#5) : loaded.cpu.reg r = cursor.cpu.reg r := by
      rw [loadCPU, registerAdvance, reg_put]
      change (if r = 0#5 then 0#64 else if r = 5#5 then _ else tested.cpu.reg r) = cursor.cpu.reg r
      by_cases zero : r = 0#5
      · subst r
        rw [ite_eq_left rfl]
        exact (reg_zero cursor.cpu).symm
      · rw [ite_eq_right zero, ite_eq_right neq]
        exact testRegs r
    have pointer := (loadedRegs 9#5 (by decide)).trans returned.output
    have value : loaded.cpu.reg 5#5 = BitVec.ofNat 64 n := by
      rw [loadCPU, registerAdvance, reg_put]
      change (if (5#5 : Reg) = 0#5 then 0#64 else if (5#5 : Reg) = 5#5 then _ else _) = _
      rw [ite_eq_right (by decide : (5#5 : Reg) ≠ 0#5), ite_eq_left rfl, testedMemory]
      exact returned.length n used outcome
    obtain ⟨after, wrote, lastCPU, lastMemory⟩ := storeLengthAt entry loaded loadedPC pointer
    refine ⟨after, ?_, ?_, ?_, ?_⟩
    · exact Path.step branch (Path.step read (Path.step wrote (Path.empty start.place.code start.place.readerBase after.machine)))
    · simp [lastCPU, CPU.advance, loadedPC, BitVec.add_assoc]
    · intro r apart
      rw [lastCPU, registerAdvance]
      exact loadedRegs r apart
    · rw [lastMemory, loadMemory, testedMemory, returned.memory, value, publishedMemory, outcome]

end Snappy.GetUncompressedLength.RISCV64

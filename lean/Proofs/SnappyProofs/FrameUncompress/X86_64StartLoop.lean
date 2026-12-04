import SnappyProofs.FrameUncompress.X86_64HeaderGate

namespace Snappy.FrameUncompress.X86_64

open X86

set_option linter.unusedSimpArgs false in
theorem zeroIndexView (s : Cpu) (reg : GPR) (live : s.ms = none) :
    let t := step (zeroIndex reg) s
    t.regs = s.regs.set reg 0#64 ∧ t.flags.df = s.flags.df ∧
      t.rip = s.rip + BitVec.ofNat 64 (zeroIndex reg).len ∧ t.mem = s.mem ∧ t.ms = none := by
  simp [zeroIndex, step, Cpu.stopped, live, wellFormed2, Operand.isMem, Cpu.readOperand,
    Cpu.writeOperand, Cpu.getReg, Cpu.setFlags, Cpu.setReg, Cpu.setRip, Cpu.undefBit, Value.writeView,
    Flags.logic, Flags.fromResult, Regs.get]

theorem acceptedLoop {start : Invocation} (entry : Entry start) {setup ready : Cpu}
    (args : ArgumentValues start setup) (gated : CapacityAt start setup ready)
    (enough : 24 + start.place.length ≤ start.place.capacity) :
    ∃ next, Path start.place.code [fetchEvent start.place.code 59 3, fetchEvent start.place.code 62 2] ready next ∧
      HeaderLoop start next 0 0 ∧ next.mem = setup.mem ∧ next.flags.df = setup.flags.df := by
  let a := step (zeroIndex .r15) ready
  let b := step (zeroIndex .rbp) a
  have readyPC : ready.rip = start.place.code + 59#64 := by
    rw [gated.pc, ite_eq_right (by omega : ¬start.place.capacity < 24 + start.place.length)]
  have readyMemory := gated.memory.symm ▸ args.original.cells
  obtain ⟨aRegs, aDF, aRip, aMem, aLive⟩ := zeroIndexView ready .r15 gated.live
  obtain ⟨bRegs, bDF, bRip, bMem, bLive⟩ := zeroIndexView a .rbp aLive
  have aPC : a.rip = start.place.code + 62#64 := by
    rw [aRip, readyPC]
    change start.place.code + 59#64 + 3#64 = _
    rw [BitVec.add_assoc] <;> rfl
  have bPC : b.rip = start.place.code + 64#64 := by
    rw [bRip, aPC]
    change start.place.code + 62#64 + 2#64 = _
    rw [BitVec.add_assoc] <;> rfl
  have p0 := fetchOnlyRow (before := ready) (after := a) entry checkedCapacity.2.2.2.2.1 readyMemory readyPC gated.live aLive rfl rfl
  have p1 := fetchOnlyRow (before := a) (after := b) entry checkedCapacity.2.2.2.2.2 (aMem.symm ▸ readyMemory) aPC aLive bLive rfl rfl
  have mem := bMem.trans (aMem.trans gated.memory)
  have keep : b.regs = ((setup.regs.set .rax (setup.regs.rax - 24#64)).set .r15 0#64).set .rbp 0#64 := by
    rw [bRegs, aRegs, gated.regs]
  refine ⟨b, p0.append p1, ⟨bPC, bLive, mem.symm ▸ args.original.cells, ?_, ?_, ?_, ?_, ?_, ?_, ?_, Nat.zero_le _, Nat.zero_le _⟩,
    mem, bDF.trans (aDF.trans gated.direction)⟩
  · rw [keep]
    exact args.data
  · rw [keep]
    exact args.size
  · rw [keep]
    exact args.requested
  · rw [keep]
    exact args.target
  · rw [keep]
    rfl
  · rw [keep]
    rfl
  · rw [keep]
    exact args.stack

end Snappy.FrameUncompress.X86_64

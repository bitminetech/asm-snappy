import SnappyProofs.Compress.X86_64Guards
import SnappyReference.Block

namespace Snappy.Compress.X86_64

open X86
open Snappy.CompressBlock.X86_64 (Access Site readOperandAccess loadWord load_eval)

set_option maxRecDepth 32768
set_option maxHeartbeats 1800000
set_option linter.unusedSimpArgs false

def addWord (s : Cpu) (reg : GPR) (value : Val) (len : Nat) : Cpu :=
  { assign s reg (s.regs.get reg + value) len with
      flags := Flags.add .q (s.regs.get reg) value s.flags }

theorem add_register (s : Cpu) (destination source : GPR) (len : Nat) (live : s.ms = none) :
    step ⟨.bin .add .q (.reg destination) (.reg source), len⟩ s =
      addWord s destination (s.regs.get source) len := by
  simp [step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.getReg,
    Cpu.writeOperand, Cpu.setReg, Cpu.setRip, Cpu.setFlags, Flags.addResult, Value.trunc_q, Value.writeView,
    addWord, assign]

theorem add_immediate (s : Cpu) (reg : GPR) (value : Val) (len : Nat) (live : s.ms = none) :
    step ⟨.bin .add .q (.reg reg) (.imm value), len⟩ s = addWord s reg value len := by
  simp [step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.getReg,
    Cpu.writeOperand, Cpu.setReg, Cpu.setRip, Cpu.setFlags, Flags.addResult, Value.trunc_q, Value.writeView,
    addWord, assign]

def promisedSize (n : Val) : Val := n / 6#64 + n + 32#64

theorem promisedSize_nat (n : Val) (fits : n.toNat < 2 ^ 32) :
    (promisedSize n).toNat = SnappyReference.blockBound n.toNat := by
  simp only [promisedSize, SnappyReference.blockBound, BitVec.toNat_add, BitVec.toNat_udiv,
    show (6#64).toNat = 6 by decide, show (32#64).toNat = 32 by decide]
  rw [Nat.mod_eq_of_lt (show n.toNat / 6 + n.toNat < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt (show n.toNat / 6 + n.toNat + 32 < 2 ^ 64 by omega)]
  omega

def outputGateTrace (base output : Val) (capacity : Nat) (finish : Val) : List Access :=
  [.fetch (base + 73) 3, .retire (base + 76), .fetch (base + 76) 4, .retire (base + 80),
   .fetch (base + 80) 3, .read output 8, .retire (base + 83),
   .fetch (base + 83) 4, .retire (base + 87), .fetch (base + 87) 6] ++
    (if capacity < 24 then [.retire finish] else
      [.retire (base + 93), .fetch (base + 93) 3, .retire (base + 96),
       .fetch (base + 96) 6, .retire finish])

structure CheckedOutput (base : Val) (before after : Cpu) : Prop where
  pc : after.rip = if (before.mem.readSize .q before.regs.r14).toNat <
      24 + SnappyReference.blockBound before.regs.r12.toNat then base + 236#64 else base + 102#64
  live : after.ms = none
  memory : after.mem = before.mem
  regs : after.regs = (before.regs.set .rax (promisedSize before.regs.r12)).set .rcx
    (before.mem.readSize .q before.regs.r14 - 24#64)

theorem replay_output_gate {base : Val} {s : Cpu} (image : ImageLoaded base s.mem)
    (live : s.ms = none) (start : s.rip = base + 73#64) (safe : canonical (base + 236#64) = true)
    (initial : s.regs.rax = s.regs.r12 / 6#64) (fits : s.regs.r12.toNat < 2 ^ 32) :
    ∃ t, ∃ n : Nat, Path base s t n (outputGateTrace base s.regs.r14 (s.mem.readSize .q s.regs.r14).toNat t.rip) ∧
      n ≤ 7 ∧ CheckedOutput base s t := by
  let capacity := s.mem.readSize .q s.regs.r14
  let a := addWord s .rax s.regs.r12 3
  let b := addWord a .rax 32#64 4
  let c := loadWord b .rcx .r14 0#64 3
  let d := subWord c .rcx 24#64 4
  have aPC : a.rip = base + 76#64 := by change s.rip + 3#64 = _; rw [start, BitVec.add_assoc]; rfl
  have bPC : b.rip = base + 80#64 := by change a.rip + 4#64 = _; rw [aPC, BitVec.add_assoc]; rfl
  have cPC : c.rip = base + 83#64 := by change b.rip + 3#64 = _; rw [bPC, BitVec.add_assoc]; rfl
  have dPC : d.rip = base + 87#64 := by change c.rip + 4#64 = _; rw [cPC, BitVec.add_assoc]; rfl
  have dReg : d.regs = (s.regs.set .rax (promisedSize s.regs.r12)).set .rcx (capacity - 24#64) := by
    simp only [d, c, b, a, subWord, addWord, loadWord, assign, Regs.get, Regs.set, BitVec.add_zero, initial,
      promisedSize, capacity]
  have fall : d.rip + 6#64 = base + 93#64 := by rw [dPC, BitVec.add_assoc]; rfl
  have dest : d.rip + 6#64 + 143#64 = base + 236#64 := by rw [fall, BitVec.add_assoc]; rfl
  have borrow : Cc.b.eval d.flags = decide (capacity.toNat < 24) := by
    change Cc.b.eval (Flags.sub .q (s.mem.readSize .q (s.regs.r14 + 0#64)) 24#64 c.flags) = _
    simp only [BitVec.add_zero]
    exact compare_borrow c capacity 24#64
  have iA : siteAt 73 = some ⟨73, [0x4c, 0x01, 0xe0],
      ⟨.bin .add .q (.reg .rax) (.reg .r12), 3⟩⟩ := by decide +kernel
  have iB : siteAt 76 = some ⟨76, [0x48, 0x83, 0xc0, 0x20],
      ⟨.bin .add .q (.reg .rax) (.imm 32#64), 4⟩⟩ := by decide +kernel
  have iC : siteAt 80 = some ⟨80, [0x49, 0x8b, 0x0e],
      ⟨.mov .q (.reg .rcx) (.mem {base := some .r14}), 3⟩⟩ := by decide +kernel
  have iD : siteAt 83 = some ⟨83, [0x48, 0x83, 0xe9, 0x18],
      ⟨.bin .sub .q (.reg .rcx) (.imm 24#64), 4⟩⟩ := by decide +kernel
  have iE : siteAt 87 = some ⟨87, [0x0f, 0x82, 0x8f, 0, 0, 0], ⟨.jcc .b 143#64, 6⟩⟩ := by decide +kernel
  have p := Path.atInstruction (after := a) iA image start live (add_register s .rax .r12 3 live) live
  have q := Path.atInstruction (before := a) (after := b) iB image aPC live (add_immediate a .rax 32 4 live) live
  have r := Path.atInstruction (before := b) (after := c) iC image bPC live (load_eval b .rcx .r14 0 3 live) live
  have u := Path.atInstruction (before := c) (after := d) iD image cPC live (sub_immediate c .rcx 24 4 live) live
  let e := d.setRip (if capacity.toNat < 24 then base + 236#64 else base + 93#64)
  have branch : step ⟨.jcc .b 143#64, 6⟩ d = e := by
    rw [jump_if d .b 143#64 6 live (by change canonical (d.rip + 6#64 + 143#64) = true; rw [dest]; exact safe)]
    change d.setRip (if Cc.b.eval d.flags then d.rip + 6#64 + 143#64 else d.rip + 6#64) = e
    rw [dest, fall, borrow]
    simp [e]
  have v := Path.atInstruction (before := d) (after := e) iE image dPC live branch live
  have inputR14 : b.regs.r14 = s.regs.r14 := rfl
  have route := p.append (q.append (r.append (u.append v)))
  by_cases low : capacity.toNat < 24
  · have pcE : e.rip = base + 236#64 := by simp [e, Cpu.setRip, low]
    have weak : capacity.toNat < 24 + SnappyReference.blockBound s.regs.r12.toNat := by omega
    refine ⟨e, 5, ?_, by decide, ⟨?_, live, rfl, dReg⟩⟩
    · simpa [outputGateTrace, wrapperObservation, Site.observation, Site.dataAccesses, readOperandAccess,
        start, aPC, bPC, cPC, dPC, pcE, Ea.addr, Ea.offset, Regs.get, inputR14, capacity, low] using route
    · exact pcE.trans (ite_eq_left weak).symm
  · have pcE : e.rip = base + 93#64 := by simp [e, Cpu.setRip, low]
    let f := cmpWord e e.regs.rcx e.regs.rax 3
    have pcF : f.rip = base + 96#64 := by change e.rip + 3#64 = _; rw [pcE, BitVec.add_assoc]; rfl
    have fallF : f.rip + 6#64 = base + 102#64 := by rw [pcF, BitVec.add_assoc]; rfl
    have destF : f.rip + 6#64 + 134#64 = base + 236#64 := by rw [fallF, BitVec.add_assoc]; rfl
    have eReg : e.regs = d.regs := rfl
    have ax : e.regs.rax = promisedSize s.regs.r12 := by simp [eReg, dReg, Regs.set]
    have cx : e.regs.rcx = capacity - 24#64 := by simp [eReg, dReg, Regs.set]
    have remain : e.regs.rcx.toNat = capacity.toNat - 24 := by
      rw [cx, BitVec.toNat_sub_of_le (by change 24 ≤ capacity.toNat; omega)]
      rfl
    have check : Cc.b.eval f.flags =
        decide (capacity.toNat < 24 + SnappyReference.blockBound s.regs.r12.toNat) := by
      change (Flags.sub .q e.regs.rcx e.regs.rax e.flags).cf = _
      rw [compare_borrow, remain, ax, promisedSize_nat _ fits]
      simp only [decide_eq_decide]
      omega
    let t := f.setRip (if capacity.toNat < 24 + SnappyReference.blockBound s.regs.r12.toNat
      then base + 236#64 else base + 102#64)
    have iF : siteAt 93 = some ⟨93, [0x48, 0x39, 0xc1], ⟨.bin .cmp .q (.reg .rcx) (.reg .rax), 3⟩⟩ := by decide +kernel
    have iG : siteAt 96 = some ⟨96, [0x0f, 0x82, 0x86, 0, 0, 0], ⟨.jcc .b 134#64, 6⟩⟩ := by decide +kernel
    have w := Path.atInstruction (before := e) (after := f) iF image pcE live (compare_regs e .rcx .rax 3 live) live
    have branchF : step ⟨.jcc .b 134#64, 6⟩ f = t := by
      rw [jump_if f .b 134#64 6 live (by change canonical (f.rip + 6#64 + 134#64) = true; rw [destF]; exact safe)]
      change f.setRip (if Cc.b.eval f.flags then f.rip + 6#64 + 134#64 else f.rip + 6#64) = t
      rw [destF, fallF, check]
      simp [t]
    have z := Path.atInstruction (before := f) (after := t) iG image pcF live branchF live
    refine ⟨t, 7, ?_, by decide, ⟨rfl, live, rfl, dReg⟩⟩
    simpa [outputGateTrace, wrapperObservation, Site.observation, Site.dataAccesses, readOperandAccess,
      start, aPC, bPC, cPC, dPC, pcE, pcF, Ea.addr, Ea.offset, Regs.get, inputR14, capacity, low] using
        route.append (w.append z)

end Snappy.Compress.X86_64

import SnappyProofs.FrameUncompress.X86_64CapacityPath
import SnappyProofs.FrameUncompress.X86_64HeaderRows

namespace Snappy.FrameUncompress.X86_64

open X86
open Snappy.ReadLength.X86_64 (Access)

def subtractRegs (s : Cpu) (dst src : GPR) (length : Nat) : Cpu :=
  move (s.setFlags (Flags.sub .q (s.regs.get dst) (s.regs.get src) s.flags)) length .q dst
    (s.regs.get dst - s.regs.get src)

set_option linter.unusedSimpArgs false in
theorem subtractRegsStep (s : Cpu) (live : s.ms = none) (dst src : GPR) (length : Nat) :
    step ⟨.bin .sub .q (.reg dst) (.reg src), length⟩ s = subtractRegs s dst src length := by
  simp [step, Cpu.stopped, live, subtractRegs, move, wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.getReg,
    Cpu.writeOperand, Cpu.setFlags, Flags.subResult]

set_option linter.unusedSimpArgs false in
theorem compareImmediate (s : Cpu) (live : s.ms = none) (left : GPR) (right : Val) (length : Nat) :
    step ⟨.bin .cmp .q (.reg left) (.imm right), length⟩ s = compareWords s length (s.regs.get left) right := by
  simp [step, Cpu.stopped, live, compareWords, wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.getReg]

set_option maxRecDepth 28000 in
private theorem loopRows :
    CheckedRow 64 ⟨.bin .cmp .q (.reg .rbp) (.reg .r13), 3⟩ ∧
    CheckedRow 67 ⟨.jcc .ae 401, 6⟩ ∧
    CheckedRow 73 ⟨.mov .q (.reg .rax) (.reg .r12), 3⟩ ∧
    CheckedRow 76 ⟨.bin .sub .q (.reg .rax) (.reg .r15), 3⟩ ∧
    CheckedRow 79 ⟨.bin .cmp .q (.reg .rax) (.imm 4), 4⟩ ∧
    CheckedRow 83 ⟨.jcc .b 451, 6⟩ := by decide +kernel

structure HeaderLoop (start : Invocation) (s : Cpu) (used produced : Nat) : Prop where
  pc : s.rip = start.place.code + 64#64
  live : s.ms = none
  memory : CellFrame start s.mem
  data : s.regs.rbx = start.place.data
  size : s.regs.r12.toNat = start.place.bytes.size
  target : s.regs.r13.toNat = start.place.length
  output : s.regs.r14 = start.place.output
  usedValue : s.regs.r15.toNat = used
  producedValue : s.regs.rbp.toNat = produced
  stack : s.regs.rsp = start.place.frameStart + 8#64
  inputBound : used ≤ start.place.bytes.size
  outputBound : produced ≤ start.place.length

def gateTrace (p : Placement) (produced : Nat) : List (List Access) :=
  [fetchEvent p.code 64 3, fetchEvent p.code 67 6] ++
    if produced = p.length then [] else
      [fetchEvent p.code 73 3, fetchEvent p.code 76 3, fetchEvent p.code 79 4, fetchEvent p.code 83 6]

def gateTarget (p : Placement) (used produced : Nat) : Val :=
  p.code + (if produced = p.length then 474#64 else if p.bytes.size < used + 4 then 540#64 else 89#64)

set_option maxRecDepth 28000 in
set_option maxHeartbeats 10000000 in
theorem gateReplay {start : Invocation} (entry : Entry start) {s : Cpu} {used produced : Nat}
    (state : HeaderLoop start s used produced) :
    ∃ final, Path start.place.code (gateTrace start.place produced) s final ∧
      final.rip = gateTarget start.place used produced ∧ final.ms = none ∧ final.mem = s.mem ∧
      ∀ r, r ≠ .rax → final.regs.get r = s.regs.get r := by
  obtain ⟨gate0, gate1, gate2, gate3, gate4, gate5⟩ := loopRows
  let a := compareWords s 3 s.regs.rbp s.regs.r13
  have aPC : a.rip = start.place.code + 67#64 := by
    change s.rip + 3#64 = _
    rw [state.pc, BitVec.add_assoc] <;> rfl
  have ran0 := fetchOnlyRow (before := s) (after := a) entry gate0 state.memory state.pc state.live state.live
    (compareWordRegs s state.live .rbp .r13 3) rfl
  have cf : a.flags.cf = decide (produced < start.place.length) := by
    change (Flags.sub .q s.regs.rbp s.regs.r13 s.flags).cf = _
    rw [carryOfSub, state.producedValue, state.target]
  have route : Cc.ae.eval a.flags = decide (produced = start.place.length) := by
    change Bool.not a.flags.cf = _
    rw [cf]
    have limit := state.outputBound
    by_cases done : produced = start.place.length
    · simp [done]
    · have incomplete : produced < start.place.length := by omega
      simp [done, incomplete]
  let b := a.setRip (start.place.code + BitVec.ofNat 64 (if Cc.ae.eval a.flags then 474 else 67 + 6))
  have ran1 := conditionalRow entry gate1 aPC state.live state.memory
    (show BitVec.ofNat 64 (67 + 6) + 401 = BitVec.ofNat 64 474 by decide +kernel) (by decide : 474 < 567)
  change Path start.place.code _ a b at ran1
  by_cases done : produced = start.place.length
  · have atDone : b.rip = gateTarget start.place used produced := by
      change start.place.code + BitVec.ofNat 64 (if Cc.ae.eval a.flags then 474 else 67 + 6) = _
      rw [route]
      simp [gateTarget, done]
    exact ⟨b, by simpa only [gateTrace, done, ite_true, List.cons_append, List.nil_append] using ran0.append ran1,
      atDone, state.live, rfl, fun _ _ => rfl⟩
  · have bPC : b.rip = start.place.code + 73#64 := by
      change start.place.code + BitVec.ofNat 64 (if Cc.ae.eval a.flags then 474 else 67 + 6) = _
      rw [route]
      simp [done]
    let c := move b 3 .q .rax b.regs.r12
    let d := subtractRegs c .rax .r15 3
    let e := compareWords d 4 d.regs.rax 4#64
    let f := e.setRip (start.place.code + BitVec.ofNat 64 (if Cc.b.eval e.flags then 540 else 83 + 6))
    have cPC : c.rip = start.place.code + 76#64 := by
      change b.rip + 3#64 = _
      rw [bPC, BitVec.add_assoc] <;> rfl
    have dPC : d.rip = start.place.code + 79#64 := by
      change c.rip + 3#64 = _
      rw [cPC, BitVec.add_assoc] <;> rfl
    have ePC : e.rip = start.place.code + 83#64 := by
      change d.rip + 4#64 = _
      rw [dPC, BitVec.add_assoc] <;> rfl
    have ran2 := fetchOnlyRow (before := b) (after := c) entry gate2 state.memory bPC state.live state.live
      (moveWord b state.live .rax .r12 3) rfl
    have ran3 := fetchOnlyRow (before := c) (after := d) entry gate3 state.memory cPC state.live state.live
      (subtractRegsStep c state.live .rax .r15 3) rfl
    have ran4 := fetchOnlyRow (before := d) (after := e) entry gate4 state.memory dPC state.live state.live
      (compareImmediate d state.live .rax 4 4) rfl
    have ran5 := conditionalRow entry gate5 ePC state.live state.memory
      (show BitVec.ofNat 64 (83 + 6) + 451 = BitVec.ofNat 64 540 by decide +kernel) (by decide : 540 < 567)
    change Path start.place.code _ e f at ran5
    have short : Cc.b.eval e.flags = decide (start.place.bytes.size < used + 4) := by
      change (Flags.sub .q (s.regs.r12 - s.regs.r15) 4#64 d.flags).cf = _
      have fits : s.regs.r15.toNat ≤ s.regs.r12.toNat := by rw [state.usedValue, state.size]; exact state.inputBound
      rw [carryOfSub, BitVec.toNat_sub_of_le fits, state.size, state.usedValue]
      congr 1
      apply propext
      change (start.place.bytes.size - used < 4) ↔ _
      have bound := state.inputBound
      omega
    refine ⟨f, ?_, ?_, state.live, rfl, ?_⟩
    · simpa only [gateTrace, done, ite_false, List.cons_append, List.nil_append] using
        ran0.append (ran1.append (ran2.append (ran3.append (ran4.append ran5))))
    · change start.place.code + BitVec.ofNat 64 (if Cc.b.eval e.flags then 540 else 83 + 6) = _
      rw [short]
      by_cases cut : start.place.bytes.size < used + 4 <;> simp [gateTarget, done, cut]
    · intro r kept
      cases r <;> first | contradiction | rfl

end Snappy.FrameUncompress.X86_64

import SnappyProofs.UncompressBlock.ARM64Guards
import SnappyProofs.UncompressBlock.ARM64SilentPrimitives

namespace Snappy.UncompressBlock.ARM64

open Arm64

private def tagLoad : Instr := .ldr .W32 .B8 false (.gpr 7) (.PostIndex (.gpr 2) 1)
private def tagMask : Instr := .logicalImm .W32 .ANDS (.gpr 8) (.gpr 7) 0x0000000300000003
private def copyBranch : Instr := .bCond .NE 148

private theorem tag_decode :
    decoded 7 = some tagLoad ∧ decoded 8 = some tagMask ∧ decoded 9 = some copyBranch := by
  decide +kernel

def tagBits (state : State) : BitVec 8 := state.mem.read8 (state.regs.regs 2#5)

def tagKind (state : State) : BitVec 32 :=
  (tagBits state).zeroExtend 32 &&& 3

theorem tag_kind_mod (state : State) : (tagKind state).toNat = (tagBits state).toNat % 4 := by
  simp only [tagKind, BitVec.toNat_and,
    BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth_of_le (by decide : 8 ≤ 32)]
  exact Nat.and_two_pow_sub_one_eq_mod _ 2

private def afterTagLoad (state : State) : State :=
  { state with
    regs := (state.regs.write 2 (state.regs.regs 2#5 + 1)).write 7 ((tagBits state).zeroExtend 64)
    pc := state.pc + 4 }

private def afterTagMask (state : State) : State :=
  { afterTagLoad state with
    regs := (afterTagLoad state).regs.write 8 ((tagKind state).zeroExtend 64)
    pstate := { n := (tagKind state).msb, z := tagKind state == 0#32, c := false, v := false }
    pc := state.pc + 8 }

def afterTag (base : Address) (state : State) : State :=
  { afterTagMask state with
    pc := base + (if tagKind state = 0#32 then 40#64 else 184#64) }

set_option linter.unusedSimpArgs false in
private theorem tag_load_effect (base : Address) (initial : State)
    (readable : initial.mem.canRead (initial.regs.regs 2#5) 1 = true) :
    (program base).evalInst tagLoad initial = afterTagLoad initial := by
  simp [Program.evalInst, execInstWithSvc, tagLoad, afterTagLoad, tagBits, evalAddrMode,
    checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, State.readReg64, State.writeReg,
    State.writeReg64, State.setStatus, State.advancePC, RegFile.read, RegFile.write,
    readable, Memory.readSized]

set_option linter.unusedSimpArgs false in
private theorem tag_mask_effect (base : Address) (initial : State) :
    (program base).evalInst tagMask (afterTagLoad initial) = afterTagMask initial := by
  simp [Program.evalInst, execInstWithSvc, tagMask, afterTagLoad, afterTagMask, tagKind,
    evalLogical, State.readReg, State.readReg32, State.readReg64, State.writeReg,
    State.writeReg64, State.setPState, State.advancePC, RegFile.read, RegFile.write, BitVec.add_assoc]

private theorem tag_branch_effect (base : Address) (initial : State)
    (pc : initial.pc = base + 28#64) :
    (program base).evalInst copyBranch (afterTagMask initial) = afterTag base initial := by
  by_cases literal : tagKind initial = 0#32 <;>
    simp [Program.evalInst, execInstWithSvc, copyBranch, afterTagMask, afterTag,
      ConditionHolds, State.setPC, State.advancePC, literal, pc, BitVec.add_assoc]

/-- Consume precisely one tag and route to the known literal or copy parser.
The raw payload is never examined by the tag dispatcher. -/
theorem replay_tag {base : Address} {initial : State}
    (running : initial.status = .Running) (loaded : ImageLoaded base initial.mem)
    (pc : initial.pc = base + 28#64) (readable : initial.mem.canRead (initial.regs.regs 2#5) 1 = true) :
    ∃ trace, MetadataRun base 3 trace [(tagBits initial).zeroExtend 64] initial (afterTag base initial) := by
  let beforeMask := afterTagLoad initial
  let beforeBranch := afterTagMask initial
  have loadStep := MetadataRun.single (by decide : 7 < 95) tag_decode.1 running loaded pc
  have feed : publicWords 7 initial tagLoad = [(tagBits initial).zeroExtend 64] := rfl
  rw [feed, tag_load_effect base initial readable] at loadStep
  have maskPC : beforeMask.pc = base + 32#64 := by
    change initial.pc + 4#64 = _
    rw [pc, BitVec.add_assoc]
    rfl
  have maskStep := MetadataRun.singleSilent (state := beforeMask) (by decide : 8 < 95) tag_decode.2.1 running loaded maskPC (by decide)
  rw [tag_mask_effect] at maskStep
  have branchPC : beforeBranch.pc = base + 36#64 := by
    change initial.pc + 8#64 = _
    rw [pc, BitVec.add_assoc]
    rfl
  have branchStep := MetadataRun.singleSilent (state := beforeBranch) (by decide : 9 < 95) tag_decode.2.2
    running loaded branchPC (by decide)
  rw [tag_branch_effect base initial pc] at branchStep
  exact ⟨_, (loadStep.append maskStep).append branchStep⟩

private theorem address_nat (address : Address) (lane : Nat)
    (nonwrapping : address.toNat + lane < 2 ^ 64) :
    (address + BitVec.ofNat 64 lane).toNat = address.toNat + lane := by
  have small : lane < 2 ^ 64 := by omega
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt small, Nat.mod_eq_of_lt nonwrapping]

/-- From an admissible outer-loop state with input left, the decoder executes
the length guard and tag dispatch. It consumes precisely the next input byte. -/
theorem replay_next_tag {initial current : State} {consumed : Nat} {decodedPrefix : ByteArray}
    (entry : CallEntry initial) (loop : LoopEntry initial current consumed decodedPrefix)
    (available : consumed < sourceSize initial) :
    ∃ final trace, MetadataRun initial.pc 5 trace
      [(initial.mem.read8 (sourceBase initial + BitVec.ofNat 64 consumed)).zeroExtend 64] current final ∧
      (let tag := initial.mem.read8 (sourceBase initial + BitVec.ofNat 64 consumed)
       final.pc = initial.pc + (if tag.toNat % 4 = 0 then 40#64 else 184#64) ∧
       final.regs.regs 2#5 = sourceBase initial + BitVec.ofNat 64 (consumed + 1) ∧
       final.regs.regs 7#5 = tag.zeroExtend 64 ∧ (final.regs.regs 8#5).toNat = tag.toNat % 4 ∧
       final.mem = current.mem ∧ final.status = .Running ∧
       (∀ index : BitVec 5, index ≠ 2#5 → index ≠ 7#5 → index ≠ 8#5 →
         final.regs.regs index = current.regs.regs index)) := by
  have loaded := loaded_outside_output entry loop.outside
  obtain ⟨guardTrace, entered⟩ := replay_guard_silent Guard.inputExhausted loop.running loaded loop.atTag
  let next := Guard.inputExhausted.after initial.pc current
  have source : current.regs.regs 2#5 = sourceBase initial + BitVec.ofNat 64 consumed := loop.sourceCursor
  have ending : current.regs.regs 3#5 = sourceBase initial + BitVec.ofNat 64 (sourceSize initial) :=
    loop.sourceEnd
  have beforeEnd : (current.regs.regs 2#5).toNat < (current.regs.regs 3#5).toNat := by
    rw [source, ending, address_nat _ _ (by have bound := entry.sourceExtent; omega),
      address_nat _ _ entry.sourceExtent]
    omega
  have noBranch : ¬ (current.regs.regs 3#5).toNat ≤ (current.regs.regs 2#5).toNat := by omega
  have nextPC : next.pc = initial.pc + 28#64 := by
    simp [next, Guard.after, Guard.destination, Guard.taken, Guard.left, Guard.right,
      Guard.index, noBranch]
  have nextRunning : next.status = .Running := loop.running
  have nextLoaded : ImageLoaded initial.pc next.mem := loaded
  have nextReadable : next.mem.canRead (next.regs.regs 2#5) 1 = true := by
    change current.mem.canRead (current.regs.regs 2#5) 1 = true
    rw [source]
    exact loop.source_readable entry (by omega)
  obtain ⟨tagTrace, tagged⟩ := replay_tag nextRunning nextLoaded nextPC nextReadable
  let final := afterTag initial.pc next
  have tag : tagBits next = initial.mem.read8 (sourceBase initial + BitVec.ofNat 64 consumed) := by
    change current.mem.read8 (current.regs.regs 2#5) = _
    rw [source]
    exact loop.source_byte entry consumed available
  rw [tag] at tagged
  have kind : tagKind next = 0#32 ↔ (tagBits next).toNat % 4 = 0 := by
    rw [← tag_kind_mod]
    exact ⟨fun h => congrArg BitVec.toNat h, fun h => BitVec.eq_of_toNat_eq h⟩
  refine ⟨final, guardTrace ++ tagTrace, entered.append tagged, ?_, ?_, ?_, ?_, rfl, loop.running, ?_⟩
  · change initial.pc + (if tagKind next = 0#32 then 40#64 else 184#64) = _
    simp [kind, tag]
  · change (current.regs.regs 2#5 + 1#64) = _
    rw [source, BitVec.ofNat_add, BitVec.add_assoc]
  · change (tagBits next).zeroExtend 64 = _
    rw [tag]

  · change ((tagKind next).zeroExtend 64).toNat = _
    rw [BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth_of_le (by decide : 32 ≤ 64),
      tag_kind_mod, tag]
  · intro index notSource notTag notKind
    simp [final, afterTag, afterTagMask, afterTagLoad, next, Guard.after, Guard.afterCompare,
      RegFile.write, notSource, notTag, notKind]

end Snappy.UncompressBlock.ARM64

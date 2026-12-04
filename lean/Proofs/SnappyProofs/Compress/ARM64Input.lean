import SnappyProofs.Compress.ARM64Scalar
import SnappyProofs.Compress.ARM64Schedule

namespace Snappy.Compress.ARM64

open Arm64

def inputPointer (s : State) : Addr := s.readReg64 .x0
def inputOffset (s : State) : Addr := s.mem.read64 (inputPointer s + 8#64)
def inputSource (s : State) : Addr := inputPointer s + inputOffset s
def inputSize (s : State) : Addr := s.mem.read64 (inputPointer s + 16#64)

theorem replay_input {base : Addr} {s : State} (image : Loaded base s.mem)
    (running : s.status = .Running) (pc : s.pc = base + 28#64)
    (offsetGrant : s.mem.canRead (inputPointer s + 8#64) 8 = true)
    (lengthGrant : s.mem.canRead (inputPointer s + 16#64) 8 = true) :
    ∃ next trace, WrapperSteps base 5 trace s next ∧ next.pc = base + 48#64 ∧
      next.readReg64 .x19 = inputSource s ∧ next.readReg64 .x20 = inputSize s ∧
      next.readReg64 .x21 = s.readReg64 .x1 ∧ next.readReg64 .x22 = s.readReg64 .x2 ∧
      next.mem = s.mem ∧ next.sp = s.sp ∧ next.status = s.status ∧
      (∀ i : BitVec 5, i ≠ 9#5 → i ≠ 19#5 → i ≠ 20#5 → i ≠ 21#5 → i ≠ 22#5 →
        next.readReg64 (.gpr i) = s.readReg64 (.gpr i)) ∧
      trace = inputSchedule base (inputPointer s) := by
  let a := assign s .x9 (inputOffset s)
  let b := assign a .x19 (inputSource s)
  let c := assign b .x20 (inputSize s)
  let d := assign c .x21 (s.readReg64 .x1)
  let next := assign d .x22 (s.readReg64 .x2)
  have atA : a.pc = base + 32#64 := by rw [assignPC, pc, BitVec.add_assoc]; rfl
  have atB : b.pc = base + 36#64 := by rw [assignPC, atA, BitVec.add_assoc]; rfl
  have atC : c.pc = base + 40#64 := by rw [assignPC, atB, BitVec.add_assoc]; rfl
  have atD : d.pc = base + 44#64 := by rw [assignPC, atC, BitVec.add_assoc]; rfl
  have start := WrapperSteps.oneAs (t := a) ⟨7, by decide⟩ pc (by decide +kernel) image running
    (eval_load base s .x9 .x0 8#64 (by intro impossible; cases impossible) offsetGrant)
  have add := WrapperSteps.oneAs (t := b) ⟨8, by decide⟩ atA (by decide +kernel) image running
    (show (program base).evalInst (.addSubShift .W64 .ADD .x19 .x0 .x9 .LSL 0) a = b by
      rw [eval_add]
      simp [a, b, inputSource, inputPointer, assign, shift64, State.writeReg64, State.readReg64,
        State.advancePC, RegFile.write, RegFile.read])
  have len := WrapperSteps.oneAs (t := c) ⟨9, by decide⟩ atB (by decide +kernel) image running
    (show (program base).evalInst (.ldr .W64 .X64 false .x20 (.Offset .x0 16#64)) b = c by
      have source : b.readReg64 .x0 = inputPointer s :=
        (assignOther a _ (by decide)).trans (assignOther s _ (by decide))
      rw [eval_load _ _ _ _ _ (by intro impossible; cases impossible) (by rw [source]; exact lengthGrant), source]
      rfl)
  have scratch := WrapperSteps.oneAs (t := d) ⟨10, by decide⟩ atC (by decide +kernel) image running
    (show (program base).evalInst (.logicalShift .W64 .ORR .x21 .xzr .x1 .LSL 0) c = d by
      rw [eval_move]
      have keep : c.readReg64 .x1 = s.readReg64 .x1 :=
        (assignOther b _ (by decide : (1 : BitVec 5) ≠ 20)).trans
          ((assignOther a _ (by decide : (1 : BitVec 5) ≠ 19)).trans (assignOther s _ (by decide)))
      rw [keep])
  have output := WrapperSteps.oneAs (t := next) ⟨11, by decide⟩ atD (by decide +kernel) image running
    (show (program base).evalInst (.logicalShift .W64 .ORR .x22 .xzr .x2 .LSL 0) d = next by
      rw [eval_move]
      have keep : d.readReg64 .x2 = s.readReg64 .x2 :=
        (assignOther c _ (by decide : (2 : BitVec 5) ≠ 21)).trans
          ((assignOther b _ (by decide : (2 : BitVec 5) ≠ 20)).trans
            ((assignOther a _ (by decide : (2 : BitVec 5) ≠ 19)).trans (assignOther s _ (by decide))))
      rw [keep])
  refine ⟨next, _, (((start.append add).append len).append scratch).append output,
    ?_, ?_, ?_, ?_, ?_, rfl, rfl, rfl, ?_, ?_⟩
  · rw [assignPC, atD, BitVec.add_assoc]; rfl
  · simp [next, d, c, b, assign, State.writeReg64, State.readReg64, State.advancePC, RegFile.write, RegFile.read]
  · simp [next, d, c, assign, State.writeReg64, State.readReg64, State.advancePC, RegFile.write, RegFile.read]
  · simp [next, d, assign, State.writeReg64, State.readReg64, State.advancePC, RegFile.write, RegFile.read]
  · simp [next, assign, State.writeReg64, State.readReg64, State.advancePC, RegFile.write, RegFile.read]
  · intro i scratchReg sourceReg countReg scratchPtrReg outputPtrReg
    exact (assignOther d _ outputPtrReg).trans ((assignOther c _ scratchPtrReg).trans
      ((assignOther b _ countReg).trans ((assignOther a _ sourceReg).trans (assignOther s _ scratchReg))))
  · have source : b.readReg64 .x0 = s.readReg64 .x0 :=
      (assignOther a _ (by decide)).trans (assignOther s _ (by decide))
    simp [instructionAccess, evalAddrMode, inputSchedule, fetchAt, readsAt, inputPointer,
      pc, atA, atB, atC, atD, source]


end Snappy.Compress.ARM64

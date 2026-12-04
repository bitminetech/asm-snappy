import SnappyModels.ReadLengthARM64Trace
import SnappyProofs.ReadLength.ARM64Decode

namespace Snappy.ReadLength.ARM64

open Arm64

theorem decoded_instruction {i : Fin Image.arm64Words.length} {inst : Instr}
    (decoded : decode Image.arm64Words[i] = some inst) : inst ∈ instructions := by
  have found : some inst ∈ Image.arm64Words.map decode := by
    rw [← decoded]
    exact List.mem_map.mpr ⟨_, List.getElem_mem _, rfl⟩
  rw [decodes_as_expected] at found
  obtain ⟨value, member, eq⟩ := List.mem_map.mp found
  simpa only [Option.some.inj eq] using member

private theorem frame_withReg (s : State) (i : BitVec 5) (v : Addr) (low : i.toNat ≤ 8) :
    callerFrame (s.writeReg64 (.gpr i) v) = callerFrame s := by
  unfold callerFrame State.writeReg64
  congr
  funext j
  by_cases scratch : j.toNat ≤ 8
  · simp only [ite_eq_left scratch]
  · have different : j ≠ i := by intro eq; rw [eq] at scratch; omega
    simp only [ite_eq_right scratch, RegFile.read, RegFile.write]
    split
    · rfl
    · exact ite_eq_right different

private theorem frame_xzr (s : State) (v : Addr) :
    callerFrame (s.writeReg64 .xzr v) = callerFrame s := rfl

@[simp] private theorem frame_adv (s : State) : callerFrame s.advancePC = callerFrame s := rfl
@[simp] private theorem frame_pc (s : State) (v : Addr) : callerFrame (s.setPC v) = callerFrame s := rfl
@[simp] private theorem frame_mem (s : State) (v : Memory) : callerFrame (s.setMem v) = callerFrame s := rfl
@[simp] private theorem frame_flags (s : State) (v : PState) : callerFrame (s.setPState v) = callerFrame s := rfl
@[simp] private theorem frame_status (s : State) (v : ExecStatus) :
    callerFrame (s.setStatus v) = callerFrame s := rfl

private def scratch : Reg → Prop
  | .gpr i => i.toNat ≤ 8
  | .sp => False
  | .xzr => True

private instance (r : Reg) : Decidable (scratch r) := by
  cases r <;> unfold scratch <;> infer_instance

private theorem frame_write (s : State) (r : Reg) (v : Addr) (allowed : scratch r) :
    callerFrame (s.writeReg64 r v) = callerFrame s := by
  cases r with
  | gpr i => exact frame_withReg s i v allowed
  | sp => exact False.elim allowed
  | xzr => rfl

private theorem frame_write_width (s : State) (w : Width) (r : Reg) (v : Addr)
    (allowed : scratch r) :
    callerFrame (s.writeReg w r v) = callerFrame s :=
  frame_write s r _ allowed

private theorem frame_compared (s : State) (w : Width) (op : AddSubOp) (r : Reg)
    (x y : Addr) (allowed : scratch r) :
    callerFrame ((let (res, flags) := evalAddSub w op x y none
      let next := s.writeReg w r res
      match flags with | some f => next.setPState f | none => next).advancePC) =
      callerFrame s := by
  generalize evalAddSub w op x y none = outcome
  obtain ⟨value, flags⟩ := outcome
  cases flags <;> exact frame_write_width _ _ _ _ allowed

private theorem frame_logic (s : State) (w : Width) (op : LogicalOp) (r : Reg)
    (x y : Addr) (allowed : scratch r) :
    callerFrame ((let (res, flags) := evalLogical w op x y s.pstate
      let next := s.writeReg w r res
      match flags with | some f => next.setPState f | none => next).advancePC) =
      callerFrame s := by
  generalize evalLogical w op x y s.pstate = outcome
  obtain ⟨value, flags⟩ := outcome
  cases flags <;> exact frame_write_width _ _ _ _ allowed

private theorem frame_ldp (s : State) :
    callerFrame (execLdp .W64 false .x2 .x3 (.Offset .x0 0) s) = callerFrame s := by
  change callerFrame (if !(s.mem.canRead (s.readReg64 .x0 + 0) 8 &&
      s.mem.canRead (s.readReg64 .x0 + 0 + 8#64) 8)
    then s.setStatus (.Exception "permission fault")
    else ((s.writeReg64 .x2 (s.mem.read64 (s.readReg64 .x0 + 0))).writeReg64 .x3
      (s.mem.read64 (s.readReg64 .x0 + 0 + 8#64))).advancePC) = _
  split
  · rfl
  · simp only [frame_adv, frame_write _ .x3 _ (by decide), frame_write _ .x2 _ (by decide)]

private theorem frame_ldrb (s : State) :
    callerFrame (execLdr .W32 .B8 false .x7 (.RegOffset .x2 .x6 .UXTX 0) s) =
      callerFrame s := by
  change callerFrame (if !s.mem.canRead (s.readReg64 .x2 +
      (s.readReg64 .x6 <<< (0 : Nat))) 1 then s.setStatus (.Exception "permission fault")
    else (s.writeReg .W32 .x7 ((s.mem.read8 (s.readReg64 .x2 +
      (s.readReg64 .x6 <<< (0 : Nat)))).zeroExtend 64)).advancePC) = _
  split
  · rfl
  · exact frame_write_width s .W32 .x7 _ (by decide)

private theorem frame_stp (s : State) :
    callerFrame (execStp .W64 .x4 .x6 (.Offset .x1 0) s) = callerFrame s := by
  change callerFrame (if !(s.mem.canWrite (s.readReg64 .x1 + 0) 8 &&
      s.mem.canWrite (s.readReg64 .x1 + 0 + 8#64) 8)
    then s.setStatus (.Exception "permission fault")
    else (s.setMem ((s.mem.write64 (s.readReg64 .x1 + 0) (s.readReg64 .x4)).write64
      (s.readReg64 .x1 + 0 + 8#64) (s.readReg64 .x6))).advancePC) = _
  split <;> rfl

private theorem frame_branch (s : State) (cond : CondCode) (off : Addr) :
    callerFrame (if ConditionHolds cond s.pstate then s.setPC (s.pc + off) else s.advancePC) =
      callerFrame s := by
  split <;> rfl

set_option maxRecDepth 12000 in
/-- The exact leaf opcodes preserve the nonvolatile register and environment
projection. This proof covers their modeled permission-fault paths. -/
theorem frame_instruction {base : Addr} {inst : Instr} (member : inst ∈ instructions) (s : State) :
    callerFrame ((program base).evalInst inst s) = callerFrame s := by
  simp only [instructions, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact frame_ldp s
  · exact frame_write_width s .W64 .x4 _ (by decide)
  · exact frame_write_width s .W64 .x5 _ (by decide)
  · exact frame_write_width s .W64 .x6 _ (by decide)
  · exact frame_compared s .W64 .SUBS .xzr _ _ (by decide)
  · exact frame_branch s .CS _
  · exact frame_ldrb s
  · exact frame_compared s .W64 .ADD .x6 _ _ (by decide)
  · exact frame_compared s .W64 .SUBS .xzr _ _ (by decide)
  · exact frame_branch s .NE _
  · exact frame_compared s .W64 .SUBS .xzr _ _ (by decide)
  · exact frame_branch s .CS _
  · exact frame_logic s .W64 .AND .x8 _ _ (by decide)
  · exact frame_write_width s .W64 .x8 _ (by decide)
  · exact frame_logic s .W64 .ORR .x4 _ _ (by decide)
  · exact frame_compared s .W64 .SUBS .xzr _ _ (by decide)
  · exact frame_branch s .CC _
  · exact frame_compared s .W64 .ADD .x5 _ _ (by decide)
  · exact frame_pc s (s.pc + (-56#64))
  · exact frame_stp s
  · exact frame_write_width s .W64 .x0 _ (by decide)
  · exact frame_pc s (s.readReg64 .lr)
  · exact frame_write_width s .W64 .x0 _ (by decide)
  · exact frame_pc s (s.readReg64 .lr)


theorem Retirement.frame {base : Addr} {s t : State} {event : Event} (retired : Retirement base event s t) :
    callerFrame t = callerFrame s := by
  obtain ⟨_, inst, _, _, decoded, rfl, _⟩ := retired.instruction
  exact frame_instruction (decoded_instruction decoded) s

theorem Path.frame {base : Addr} {s t : State} {events : List Event} (path : Path base events s t) :
    callerFrame t = callerFrame s := by
  induction path with
  | refl => rfl
  | step retired _ ih => exact ih.trans retired.frame

end Snappy.ReadLength.ARM64

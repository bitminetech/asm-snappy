import SnappyProofs.UncompressBlock.ARM64Replay

namespace Snappy.UncompressBlock.ARM64

open Arm64

/-- Preserve all state apart from integer scratch registers, condition flags,
the instruction pointer, ordinary memory, and execution status. -/
def stableState (state : State) : State :=
  { state with
    regs := RegFile.empty
    pc := 0
    pstate := PState.zero
    mem := Memory.empty
    status := .Running }

structure PreservesAbi (before after : State) : Prop where
  stable : stableState after = stableState before
  registers : ∀ index : BitVec 5, 13 ≤ index.toNat → after.regs.regs index = before.regs.regs index

theorem PreservesAbi.refl (state : State) : PreservesAbi state state :=
  ⟨rfl, fun _ _ => rfl⟩

theorem PreservesAbi.trans {first second third : State}
    (a : PreservesAbi first second) (b : PreservesAbi second third) : PreservesAbi first third :=
  ⟨b.stable.trans a.stable, fun index safe => (b.registers index safe).trans (a.registers index safe)⟩

theorem PreservesAbi.link {before after : State} (preserved : PreservesAbi before after) :
    after.readReg64 (.gpr 30) = before.readReg64 (.gpr 30) :=
  preserved.registers 30#5 (by decide)

private theorem write_abi (state : State) (dst : Reg) (value : BitVec 64)
    (allowed : clobberable dst = true) : PreservesAbi state (state.writeReg64 dst value) := by
  cases dst with
  | xzr => exact PreservesAbi.refl state
  | sp => cases allowed
  | gpr n =>
    have low : n.toNat < 13 := by simpa [clobberable, BitVec.lt_def] using allowed
    refine ⟨by rfl, fun index high => ?_⟩
    have different : index ≠ n := by intro h; subst index; omega
    by_cases zero : (n == 31#5) = true
    · simp [State.writeReg64, zero]
    · simp [State.writeReg64, RegFile.write, zero, different]

private theorem operand_write_abi (state : State) (width : Width) (dst : Reg) (value : BitVec 64)
    (allowed : clobberable dst = true) : PreservesAbi state (state.writeReg width dst value) :=
  write_abi state _ _ allowed

private theorem writeback_destination (state : State) (address : AddrMode)
    (allowed : localAddress address = true) :
    ∀ dst value, (evalAddrMode state address).2 = some (dst, value) → clobberable dst = true := by
  cases address with
  | Offset register offset =>
    intro dst value written
    simp [evalAddrMode] at written
  | PostIndex register amount =>
    intro dst value written
    simp [evalAddrMode] at written
    obtain ⟨rfl, _⟩ := written
    cases register with
    | xzr | sp => cases allowed
    | gpr reg =>
      simp [localAddress, Bool.and_eq_true, Bool.or_eq_true] at allowed
      rcases allowed.1 with (h | h) | h <;> subst reg <;> decide
  | _ => cases allowed

private theorem writeback_abi (state destination : State) (address : AddrMode)
    (allowed : localAddress address = true) :
    PreservesAbi destination
      (match (evalAddrMode state address).2 with
      | some (dst, value) => destination.writeReg64 dst value
      | none => destination) := by
  rcases h : (evalAddrMode state address).2 with _ | ⟨dst, value⟩
  · exact .refl destination
  · exact write_abi destination _ _ (writeback_destination state address allowed dst value h)

private theorem flags_advance_abi (state : State) (flags : Option PState) :
    PreservesAbi state ((match flags with | some f => state.setPState f | none => state).advancePC) := by
  cases flags <;> exact ⟨rfl, fun _ _ => rfl⟩

private theorem mem_abi (state : State) (memory : Memory) : PreservesAbi state (state.setMem memory) :=
  ⟨rfl, fun _ _ => rfl⟩

private theorem status_abi (state : State) (status : ExecStatus) : PreservesAbi state (state.setStatus status) :=
  ⟨rfl, fun _ _ => rfl⟩

private theorem pc_abi (state : State) (pc : Address) : PreservesAbi state (state.setPC pc) :=
  ⟨rfl, fun _ _ => rfl⟩

private theorem advance_abi (state : State) : PreservesAbi state state.advancePC :=
  ⟨rfl, fun _ _ => rfl⟩

private theorem branch_abi (state : State) (target : Address) (taken : Bool) :
    PreservesAbi state (if taken then state.setPC target else state.advancePC) := by
  cases taken
  · exact advance_abi _
  · exact pc_abi _ _

set_option maxHeartbeats 500000 in
private theorem permitted_abi (base : Address) (state : State) (instruction : Instr)
    (allowed : permitted instruction = true) :
    PreservesAbi state ((program base).evalInst instruction state) := by
  cases instruction <;> try contradiction
  case ldr w size signed rt address =>
    change (clobberable rt && localAddress address) = true at allowed
    simp only [Bool.and_eq_true] at allowed
    obtain ⟨rtOk, addrOk⟩ := allowed
    simp only [Program.evalInst, execInstWithSvc, execLdr]
    split
    · exact status_abi _ _
    · split
      · exact status_abi _ _
      · exact ((writeback_abi state state address addrOk).trans (operand_write_abi _ _ _ _ rtOk)).trans
          (advance_abi _)
  case ldp w signed first second address =>
    change (clobberable first && clobberable second && localAddress address) = true at allowed
    simp only [Bool.and_eq_true] at allowed
    obtain ⟨⟨firstOk, secondOk⟩, addrOk⟩ := allowed
    cases signed <;> cases w <;>
      simp only [Program.evalInst, execInstWithSvc, execLdp, Bool.false_eq_true, ite_false, ite_true] <;>
      split <;>
      first
      | exact status_abi _ _
      | (split
         · exact status_abi _ _
         · exact (((writeback_abi state state address addrOk).trans (operand_write_abi _ _ _ _ firstOk)).trans
             (operand_write_abi _ _ _ _ secondOk)).trans (advance_abi _))
  case str size rt address =>
    change localAddress address = true at allowed
    simp only [Program.evalInst, execInstWithSvc, execStr]
    split
    · exact status_abi _ _
    · split
      · exact status_abi _ _
      · exact ((mem_abi _ _).trans (writeback_abi state _ address allowed)).trans (advance_abi _)
  all_goals
    unfold Program.evalInst execInstWithSvc
    first
    | exact pc_abi _ _
    | exact branch_abi _ _ _
    | exact (operand_write_abi _ _ _ _ allowed).trans (advance_abi _)
    | exact (operand_write_abi _ _ _ _ allowed).trans (flags_advance_abi _ _)

/-- Live instructions in this image leave ABI registers, all SIMD state,
SP and the modeled syscall state unchanged. -/
theorem TracedSteps.preservesAbi {base : Address} {first final : State}
    {steps : Nat} {trace : List Access}
    (execution : TracedSteps base steps trace first final) : PreservesAbi first final := by
  induction execution with
  | done state => exact .refl state
  | @step state _ instruction _ _ site _ _ _ ih =>
    obtain ⟨index, inside, _, decodedAt⟩ := site
    have allowed := permitted_image ⟨index, inside⟩
    have permitted : permitted instruction = true := by simpa [decodedAt] using allowed
    exact (permitted_abi base state instruction permitted).trans ih

end Snappy.UncompressBlock.ARM64

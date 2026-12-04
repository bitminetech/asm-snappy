import SnappyProofs.CompressBlock.ARM64Prefix

namespace Snappy.CompressBlock.ARM64

open Arm64

def clobberable (mayChange : BitVec 5 → Bool) : Reg → Bool
  | .xzr => true
  | .sp => false
  | .gpr n => mayChange n

def localAddr (mayChange : BitVec 5 → Bool) : AddrMode → Bool
  | .PreIndex reg _ | .PostIndex reg _ => clobberable mayChange reg
  | _ => true

def permittedFor (mayChange : BitVec 5 → Bool) : Instr → Bool
  | .ldr _ _ _ rt addr => clobberable mayChange rt && localAddr mayChange addr
  | .ldp _ _ rt rt' addr => clobberable mayChange rt && clobberable mayChange rt' && localAddr mayChange addr
  | .str _ _ addr | .stp _ _ _ addr => localAddr mayChange addr
  | .moveWide _ _ rd _ _ | .bitfield _ _ rd _ _ _
  | .logicalImm _ _ rd _ _ | .logicalShift _ _ rd _ _ _ _
  | .addSubImm _ _ rd _ _ _ | .addSubShift _ _ rd _ _ _ _
  | .dataProc2 _ _ rd _ _ | .dataProc3 _ _ rd _ _ _ => clobberable mayChange rd
  | .b _ | .bCond _ _ | .cbz _ _ _ _ => true
  | .ret r => decide (r = .lr)
  | _ => false

private def callerClobber (i : BitVec 5) : Bool := decide (i.toNat < 18 ∧ i ≠ 1 ∧ i ≠ 2)

def permitted : Instr → Bool := permittedFor callerClobber

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem image_permitted : ∀ i : Fin Image.arm64Words.length,
    (decode Image.arm64Words[i]).any permitted = true := by
  decide +kernel

/-- Preserve all state apart from integer scratch registers, condition flags,
the instruction pointer, ordinary memory, and execution status. -/
def stableState (state : State) : State :=
  { state with
    regs := RegFile.empty
    pc := 0
    pstate := PState.zero
    mem := Memory.empty
    status := .Running }

structure PreservesRegisters (mayChange : BitVec 5 → Bool) (before after : State) : Prop where
  stable : stableState after = stableState before
  registers : ∀ index : BitVec 5, mayChange index = false → after.regs.regs index = before.regs.regs index

abbrev PreservesAbi := PreservesRegisters callerClobber

theorem PreservesRegisters.refl (mayChange : BitVec 5 → Bool) (state : State) :
    PreservesRegisters mayChange state state :=
  ⟨rfl, fun _ _ => rfl⟩

theorem PreservesRegisters.trans {mayChange : BitVec 5 → Bool} {first second third : State}
    (a : PreservesRegisters mayChange first second) (b : PreservesRegisters mayChange second third) :
    PreservesRegisters mayChange first third :=
  ⟨b.stable.trans a.stable, fun index safe => (b.registers index safe).trans (a.registers index safe)⟩

theorem PreservesAbi.link {before after : State} (preserved : PreservesAbi before after) :
    after.readReg64 (.gpr 30) = before.readReg64 (.gpr 30) :=
  preserved.registers 30#5 (by decide)

/-- The compressor keeps the caller's scratch and output-slot pointers
throughout the linked leaf. -/
theorem PreservesAbi.scratchPointer {before after : State} (preserved : PreservesAbi before after) :
    after.readReg64 .x1 = before.readReg64 .x1 :=
  preserved.registers 1#5 (by decide)

theorem PreservesAbi.cursorPointer {before after : State} (preserved : PreservesAbi before after) :
    after.readReg64 .x2 = before.readReg64 .x2 :=
  preserved.registers 2#5 (by decide)

private theorem write_abi {mayChange : BitVec 5 → Bool} (state : State) (dst : Reg) (value : BitVec 64)
    (allowed : clobberable mayChange dst = true) : PreservesRegisters mayChange state (state.writeReg64 dst value) := by
  cases dst with
  | xzr => exact PreservesRegisters.refl _ state
  | sp => cases allowed
  | gpr n =>
    refine ⟨by rfl, fun index high => ?_⟩
    have different : index ≠ n := by
      intro h
      subst index
      change mayChange n = true at allowed
      rw [allowed] at high
      contradiction
    by_cases zero : (n == 31#5) = true
    · simp [State.writeReg64, zero]
    · simp [State.writeReg64, RegFile.write, zero, different]

private theorem operand_write_abi {mayChange : BitVec 5 → Bool} (state : State) (width : Width) (dst : Reg) (value : BitVec 64)
    (allowed : clobberable mayChange dst = true) : PreservesRegisters mayChange state (state.writeReg width dst value) :=
  write_abi state _ _ allowed

private theorem writeback_destination {mayChange : BitVec 5 → Bool} (state : State) (address : AddrMode)
    (allowed : localAddr mayChange address = true) :
    ∀ dst value, (evalAddrMode state address).2 = some (dst, value) → clobberable mayChange dst = true := by
  cases address <;> intro dst value written <;> simp [evalAddrMode] at written
  case PreIndex register amount =>
    obtain ⟨rfl, _⟩ := written
    exact allowed
  case PostIndex register amount =>
    obtain ⟨rfl, _⟩ := written
    exact allowed

private theorem writeback_abi {mayChange : BitVec 5 → Bool} (state destination : State) (address : AddrMode)
    (allowed : localAddr mayChange address = true) :
    PreservesRegisters mayChange destination
      (match (evalAddrMode state address).2 with
      | some (dst, value) => destination.writeReg64 dst value
      | none => destination) := by
  rcases h : (evalAddrMode state address).2 with _ | ⟨dst, value⟩
  · exact .refl _ destination
  · exact write_abi destination _ _ (writeback_destination state address allowed dst value h)

private theorem flags_advance_abi {mayChange : BitVec 5 → Bool} (state : State) (flags : Option PState) :
    PreservesRegisters mayChange state ((match flags with | some f => state.setPState f | none => state).advancePC) := by
  cases flags <;> exact ⟨rfl, fun _ _ => rfl⟩

private theorem mem_abi {mayChange : BitVec 5 → Bool} (state : State) (memory : Memory) : PreservesRegisters mayChange state (state.setMem memory) :=
  ⟨rfl, fun _ _ => rfl⟩

private theorem status_abi {mayChange : BitVec 5 → Bool} (state : State) (status : ExecStatus) : PreservesRegisters mayChange state (state.setStatus status) :=
  ⟨rfl, fun _ _ => rfl⟩

private theorem pc_abi {mayChange : BitVec 5 → Bool} (state : State) (pc : Addr) : PreservesRegisters mayChange state (state.setPC pc) :=
  ⟨rfl, fun _ _ => rfl⟩

private theorem advance_abi {mayChange : BitVec 5 → Bool} (state : State) : PreservesRegisters mayChange state state.advancePC :=
  ⟨rfl, fun _ _ => rfl⟩

private theorem branch_abi {mayChange : BitVec 5 → Bool} (state : State) (target : Addr) (taken : Bool) :
    PreservesRegisters mayChange state (if taken then state.setPC target else state.advancePC) := by
  cases taken
  · exact advance_abi _
  · exact pc_abi _ _

set_option maxHeartbeats 500000 in
theorem permitted_abi {mayChange : BitVec 5 → Bool} (base : Addr) (state : State) (instruction : Instr)
    (allowed : permittedFor mayChange instruction = true) :
    PreservesRegisters mayChange state ((program base).evalInst instruction state) := by
  cases instruction <;> try contradiction
  case ldr w size signed rt address =>
    change (clobberable mayChange rt && localAddr mayChange address) = true at allowed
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
    change (clobberable mayChange first && clobberable mayChange second && localAddr mayChange address) = true at allowed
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
    change localAddr mayChange address = true at allowed
    simp only [Program.evalInst, execInstWithSvc, execStr]
    split
    · exact status_abi _ _
    · split
      · exact status_abi _ _
      · exact ((mem_abi _ _).trans (writeback_abi state _ address allowed)).trans (advance_abi _)
  case stp width rt rt' address =>
    change localAddr mayChange address = true at allowed
    cases width <;> simp only [Program.evalInst, execInstWithSvc, execStp]
    all_goals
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

/-- Every instruction fetched from the linked compression leaf
preserves SP, the platform and callee-saved GPRs, the vector registers,
and the modeled environment. -/
theorem site_preserves_abi {base : Addr} {before : State} {index : Fin Image.arm64Words.length}
    {instruction : Instr} (decoded : decode Image.arm64Words[index] = some instruction) :
    PreservesAbi before ((program base).evalInst instruction before) := by
  have allowed := image_permitted index
  rw [decoded] at allowed
  exact permitted_abi base before instruction allowed

theorem site_return_register {index : Fin Image.arm64Words.length} {r : Reg}
    (opcode : decode Image.arm64Words[index] = some (.ret r)) : r = .lr := by
  have allowed := image_permitted index
  rw [opcode] at allowed
  exact of_decide_eq_true allowed

theorem FetchedStep.abi {base : Addr} {s t : State} (step : FetchedStep base s t) :
    PreservesAbi s t := by
  cases step with
  | exec _ _ _ opcode evaluated => exact evaluated ▸ site_preserves_abi opcode

theorem FetchedSteps.abi {base : Addr} {s t : State} (steps : FetchedSteps base s t) :
    PreservesAbi s t := by
  induction steps with
  | refl => exact PreservesRegisters.refl _ _
  | step first _ tail => exact first.abi.trans tail

end Snappy.CompressBlock.ARM64

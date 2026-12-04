import SnappyProofs.UncompressBlock.ARM64Authorization
import SnappyProofs.UncompressBlock.ARM64InstructionClass

namespace Snappy.UncompressBlock.ARM64

open Arm64

private def offsetOf : Instr → Option Address
  | .b delta | .bCond _ delta | .cbz _ _ _ delta => some delta
  | _ => none

private theorem image_offset_alignment :
    ∀ site : Fin 95, (((decoded site.val).bind offsetOf).map (fun offset =>
      (BitVec.ofNat 64 (4 * site.val) + offset).toNat % 4 == 0)).getD true = true := by
  decide +kernel

private theorem branch_address {index : Nat} {instruction : Instr} {offset : Address} (base : Address)
    (inside : index < 95) (decodedAt : decoded index = some instruction)
    (displacement : offsetOf instruction = some offset) :
    base + BitVec.ofNat 64 (4 * index) + offset =
      base + BitVec.ofNat 64 (4 * displacementTarget index offset) := by
  have checked := image_offset_alignment ⟨index, inside⟩
  simp only [decodedAt, Option.bind, displacement, Option.map_some, Option.getD_some, beq_iff_eq] at checked
  rw [BitVec.add_assoc]
  congr 1
  apply BitVec.eq_of_toNat_eq
  unfold displacementTarget
  have quotient : 4 * ((BitVec.ofNat 64 (4 * index) + offset).toNat / 4) =
      (BitVec.ofNat 64 (4 * index) + offset).toNat := by omega
  rw [quotient]
  simp

def ModeledNext (base : Address) (index : Nat) (instruction : Instr) (start final : State) : Prop :=
  match instruction with
  | .ret register => final.pc = start.readReg64 register
  | _ => ∃ next ∈ successors index, final.pc = base + BitVec.ofNat 64 (4 * next)

private theorem pc_next (base : Address) (index : Nat) :
    base + BitVec.ofNat 64 (4 * index) + 4#64 = base + BitVec.ofNat 64 (4 * (index + 1)) := by
  simp only [Nat.mul_add, Nat.mul_one, BitVec.ofNat_add, BitVec.add_assoc]

private theorem advance_site {base : Address} {index : Nat} {instruction : Instr} {current : State}
    (nextEdge : index + 1 ∈ successors index)
    (sitePC : current.pc = base + BitVec.ofNat 64 (4 * index))
    (actual : ((program base).evalInst instruction current).pc = current.pc + 4#64) :
    ∃ next ∈ successors index, ((program base).evalInst instruction current).pc = base + BitVec.ofNat 64 (4 * next) :=
  ⟨index + 1, nextEdge, by rw [actual, sitePC, pc_next]⟩

set_option linter.unusedSimpArgs false in
private theorem load_pc (base : Address) (state : State) (width : Width) (size : MemWidth)
    (signed : Bool) (dst : Reg) (address : AddrMode)
    (running : ((program base).evalInst (.ldr width size signed dst address) state).status = .Running) :
    ((program base).evalInst (.ldr width size signed dst address) state).pc = state.pc + 4 := by
  have readable := surviving_load width size signed dst address running
  cases aligned : checkAddrSPAligned state address
  · simp [Program.evalInst, execInstWithSvc, State.setStatus, aligned] at running
  · rcases writeback : (evalAddrMode state address).2 with _ | ⟨reg, value⟩ <;>
      simp [Program.evalInst, execInstWithSvc, State.advancePC, State.writeReg,
        State.writeReg64, aligned, readable, writeback]

set_option linter.unusedSimpArgs false in
private theorem store_pc (base : Address) (state : State) (size : MemWidth) (src : Reg) (address : AddrMode)
    (running : ((program base).evalInst (.str size src address) state).status = .Running) :
    ((program base).evalInst (.str size src address) state).pc = state.pc + 4 := by
  have writable := surviving_store size src address running
  cases aligned : checkAddrSPAligned state address
  · simp [Program.evalInst, execInstWithSvc, State.setStatus, aligned] at running
  · rcases writeback : (evalAddrMode state address).2 with _ | ⟨reg, value⟩ <;>
      simp [Program.evalInst, execInstWithSvc, State.advancePC, State.writeReg,
        State.writeReg64, State.setMem, aligned, writable, writeback]

set_option linter.unusedSimpArgs false in
private theorem load_pair_pc (base : Address) (state : State) (width : Width) (signed : Bool)
    (first second : Reg) (address : AddrMode)
    (running : ((program base).evalInst (.ldp width signed first second address) state).status = .Running) :
    ((program base).evalInst (.ldp width signed first second address) state).pc = state.pc + 4 := by
  have readable := surviving_pair width signed first second address running
  cases aligned : checkAddrSPAligned state address
  · simp [Program.evalInst, execInstWithSvc, State.setStatus, aligned] at running
  · rcases writeback : (evalAddrMode state address).2 with _ | ⟨reg, value⟩ <;> cases width <;> cases signed <;>
      first
      | (change state.mem.canRead (evalAddrMode state address).1 4 = true ∧
            state.mem.canRead ((evalAddrMode state address).1 + 4#64) 4 = true at readable
         simp [Program.evalInst, execInstWithSvc, State.advancePC, State.writeReg,
           State.writeReg64, aligned, readable.1, readable.2, writeback]
         done)
      | (change state.mem.canRead (evalAddrMode state address).1 8 = true ∧
            state.mem.canRead ((evalAddrMode state address).1 + 8#64) 8 = true at readable
         simp [Program.evalInst, execInstWithSvc, State.advancePC, State.writeReg,
           State.writeReg64, aligned, readable.1, readable.2, writeback]
         done)

set_option linter.unusedSimpArgs false in
theorem evaluated_next {base : Address} {index : Nat} {current : State} {instruction : Instr}
    (inside : index < 95) (decodedAt : decoded index = some instruction)
    (sitePC : current.pc = base + BitVec.ofNat 64 (4 * index))
    (running : ((program base).evalInst instruction current).status = .Running) :
    ModeledNext base index instruction current ((program base).evalInst instruction current) := by
  have allowedModel := permitted_image ⟨index, inside⟩
  have allowed : permitted instruction = true := by simpa [decodedAt] using allowedModel
  cases local_instruction_of_permitted allowed
  case ret register => rfl
  case b offset =>
    refine ⟨displacementTarget index offset, by simp [successors, decodedAt], ?_⟩
    change current.pc + offset = _
    rw [sitePC, branch_address _ inside decodedAt rfl]
  case bCond condition offset =>
    change ∃ next ∈ successors index,
      (if ConditionHolds condition current.pstate then current.setPC (current.pc + offset)
        else current.advancePC).pc = _
    split
    · refine ⟨displacementTarget index offset, by simp [successors, decodedAt], ?_⟩
      change current.pc + offset = _
      rw [sitePC, branch_address _ inside decodedAt rfl]
    · exact ⟨index + 1, by simp [successors, decodedAt], by rw [State.advancePC, sitePC, pc_next]⟩
  case cbz width nonzero register offset =>
    let condition := if nonzero then (current.readReg width register == 0#64) != true
      else current.readReg width register == 0#64
    change ∃ next ∈ successors index,
      (if condition then current.setPC (current.pc + offset) else current.advancePC).pc = _
    by_cases taken : condition = true
    · rw [ite_eq_left taken]
      refine ⟨displacementTarget index offset, by simp [successors, decodedAt], ?_⟩
      change current.pc + offset = _
      rw [sitePC, branch_address _ inside decodedAt rfl]
    · rw [ite_eq_right taken]
      exact ⟨index + 1, by simp [successors, decodedAt], by rw [State.advancePC, sitePC, pc_next]⟩
  all_goals apply advance_site (by simp [successors, decodedAt]) sitePC
  case ldr => exact load_pc _ _ _ _ _ _ _ running
  case str => exact store_pc _ _ _ _ _ running
  case ldp => exact load_pair_pc _ _ _ _ _ _ _ running
  all_goals
    simp only [Program.evalInst, execInstWithSvc, execAddSubImm, execAddSubShift, execLogicalImm,
      execLogicalShift, execMoveWide, execBitfield, execDataProc2]
    first
    | rfl
    | split <;> rfl

end Snappy.UncompressBlock.ARM64

import SnappyProofs.CompressSize.RISCV64Replay
import SnappyProofs.CompressSize.EthLib

noncomputable section

namespace Snappy.CompressSize.RISCV64

open LeanRV64D LeanRV64D.Functions
open SnappyProofs.RISCV64Scalar

/-- Scalar operations between the public length check and the output store. -/
private inductive Arithmetic
  | left (dest source : Reg) (amount : BitVec 6)
  | right (dest source : Reg) (amount : BitVec 6)
  | compressedLeft (dest : Reg) (amount : BitVec 6)
  | compressedAdd (dest source : Reg)
  | addImmediate (dest source : Reg) (imm : BitVec 12)

private def Arithmetic.bytes : Arithmetic → Nat
  | .compressedLeft .. | .compressedAdd .. => 2
  | _ => 4

private def Arithmetic.ast : Arithmetic → instruction
  | .left d x n => .SHIFTIOP (n, .Regidx x, .Regidx d, .SLLI)
  | .right d x n => .SHIFTIOP (n, .Regidx x, .Regidx d, .SRLI)
  | .compressedLeft d n => .C_SLLI (n, .Regidx d)
  | .compressedAdd d x => .C_ADD (.Regidx d, .Regidx x)
  | .addImmediate d x n => .ITYPE (n, .Regidx x, .Regidx d, .ADDI)

private def Arithmetic.result (state : CPU) : Arithmetic → CPU
  | .left d x n => (state.put d (state.reg x <<< n.toNat)).advance 4
  | .right d x n => (state.put d (state.reg x >>> n.toNat)).advance 4
  | .compressedLeft d n => (state.put d (state.reg d <<< n.toNat)).advance 2
  | .compressedAdd d x => (state.put d (state.reg d + state.reg x)).advance 2
  | .addImmediate d x n => (state.put d (state.reg x + n.signExtend 64)).advance 4

private def plan : List Arithmetic :=
  [.left 6 12 2, .compressedAdd 6 12,
    .left 5 6 4, .compressedAdd 6 5,
    .left 5 6 8, .compressedAdd 6 5,
    .left 5 6 16, .compressedAdd 6 5,
    .compressedLeft 6 1, .compressedAdd 6 12,
    .right 6 6 34, .compressedAdd 6 12,
    .addImmediate 6 6 56]

theorem arithmetic_sites :
    ((sites.drop 4).take 13).map (fun site => (site.encoding.bytes.length, site.instruction)) =
      plan.map (fun action => (action.bytes, action.ast)) := rfl

private theorem Arithmetic.retired (m : RegisterMachine) (s : CPU) (view : RegistersAgree m s)
    (action : Arithmetic) : RegisterRetires m action.bytes action.ast (action.result s) := by
  cases action with
  | left d x n =>
    apply retire_register_write m s view 4 _ d (s.reg x <<< n.toNat)
    exact run_SHIFTIOP _ s (view.next (s.advance 4).pc) d x n .SLLI
  | right d x n =>
    apply retire_register_write m s view 4 _ d (s.reg x >>> n.toNat)
    exact run_SHIFTIOP _ s (view.next (s.advance 4).pc) d x n .SRLI
  | compressedLeft d n =>
    apply retire_expanded_register_write m s view 2 _
      (.SHIFTIOP (n, .Regidx d, .Regidx d, .SLLI)) d (s.reg d <<< n.toNat)
    · rfl
    · exact run_SHIFTIOP _ s (view.next (s.advance 2).pc) d d n .SLLI
  | compressedAdd d x =>
    apply retire_expanded_register_write m s view 2 _
      (.RTYPE (.Regidx x, .Regidx d, .Regidx d, .ADD)) d (s.reg d + s.reg x)
    · rfl
    · exact run_RTYPE _ s (view.next (s.advance 2).pc) d d x .ADD
  | addImmediate d x n =>
    apply retire_register_write m s view 4 _ d (s.reg x + n.signExtend 64)
    exact run_ITYPE _ s (view.next (s.advance 4).pc) d x n .ADDI

def runArithmetic : List (Nat × instruction) → SailM Bool
  | [] => pure true
  | (bytes, instruction) :: tail =>
    retireScalar bytes instruction >>= fun finished =>
      if finished then runArithmetic tail else pure false

private theorem arithmetic_retired (m : RegisterMachine) (s : CPU) (view : RegistersAgree m s)
    (actions : List Arithmetic) :
    ∃ m', (runArithmetic (actions.map (fun action => (action.bytes, action.ast)))).run m = .ok true m' ∧
      RegistersAgree m' (actions.foldl Arithmetic.result s) ∧ m'.mem = m.mem ∧
      SystemRegistersAgree m m' := by
  induction actions generalizing m s with
  | nil => exact ⟨m, rfl, view, rfl, fun _ _ => rfl⟩
  | cons action tail ih =>
    obtain ⟨interim, step, view', mem', system'⟩ := action.retired m s view
    obtain ⟨final, rest, viewFinal, memFinal, systemFinal⟩ := ih interim (action.result s) view'
    refine ⟨final, ?_, viewFinal, memFinal.trans mem', system'.trans systemFinal⟩
    change ((retireScalar action.bytes action.ast) >>= fun finished =>
      if finished then runArithmetic (tail.map (fun a => (a.bytes, a.ast))) else pure false).run m = _
    rw [run_bind_ok _ _ _ _ _ step]
    exact rest

def arithmeticResult (s : CPU) : CPU := plan.foldl Arithmetic.result s

theorem arithmetic_pc (s : CPU) : (arithmeticResult s).pc = s.pc + 38#64 := by
  simp [arithmeticResult, plan, Arithmetic.result, CPU.advance, CPU.put, BitVec.add_assoc]

theorem arithmetic_result (s : CPU) :
    (arithmeticResult s).reg 6 = divSixShiftAdd (s.reg 12) + s.reg 12 + 56 := by
  simp [arithmeticResult, plan, Arithmetic.result, CPU.reg, CPU.put, CPU.advance,
    divSixShiftAdd, BitVec.add_comm]

structure ArithmeticRegisters (m : RegisterMachine) (before : CPU) : Prop where
  pc : m.regs.get? .PC = some (before.pc + 38#64)
  size : readGpr m 6 = some (before.reg 12 / 6 + before.reg 12 + 56)

set_option maxHeartbeats 4000000 in
/-- The thirteen decoded arithmetic instructions retire in the pinned Sail
model and write the computed size into t1, while preserving RAM. -/
theorem run_linked_arithmetic (m : RegisterMachine) (s : CPU) (view : RegistersAgree m s)
    (accepted : (s.reg 12).toNat < 2 ^ 32) :
    ∃ m', (runArithmetic (((sites.drop 4).take 13).map
        (fun site => (site.encoding.bytes.length, site.instruction)))).run m = .ok true m' ∧
      ArithmeticRegisters m' s ∧ m'.mem = m.mem ∧ SystemRegistersAgree m m' := by
  rw [arithmetic_sites]
  obtain ⟨after, execution, projected, memory, system⟩ := arithmetic_retired m s view plan
  refine ⟨after, execution, ?_, memory, system⟩
  have arithmetic := arithmetic_result s
  rw [divSixShiftAdd_correct _ accepted] at arithmetic
  have pc : after.regs.get? .PC = some (arithmeticResult s).pc := projected.pc
  have size : readGpr after 6 = some ((arithmeticResult s).reg 6) := projected.gprs 6
  rw [arithmetic_pc] at pc
  rw [arithmetic] at size
  exact ⟨pc, size⟩

private def StartsAt (offset : Nat) : List Site → Prop
  | [] => True
  | site :: rest => site.offset = offset ∧ StartsAt (offset + site.encoding.bytes.length) rest

private theorem Arithmetic.result_pc (action : Arithmetic) (s : CPU) :
    (action.result s).pc = s.pc + BitVec.ofNat 64 action.bytes := by
  cases action <;> rfl

set_option maxHeartbeats 3000000 in
private theorem fetch_arithmetic (entry : RegisterMachine) (memory : Memory) (base : Addr)
    (code : CallCode entry memory base) (profile : DecodeProfile entry) (bare : BareMachine entry)
    (path : List Site) (actions : List Arithmetic) (offset : Nat)
    (positions : StartsAt offset path)
    (registered : ∀ site ∈ path, site ∈ sites)
    (decoded : path.map (fun site => (site.encoding.bytes.length, site.instruction)) =
      actions.map (fun action => (action.bytes, action.ast)))
    (m : RegisterMachine) (s : CPU) (view : RegistersAgree m s) (same : SystemRegistersAgree entry m)
    (wherePC : s.pc = base + BitVec.ofNat 64 offset) (ram : RAMAgrees memory m) :
    ∃ after, FetchedRun base m path after ∧ RegistersAgree after (actions.foldl Arithmetic.result s) ∧
      after.mem = m.mem ∧ SystemRegistersAgree m after := by
  induction actions generalizing path offset m s with
  | nil =>
    cases path with
    | nil => exact ⟨m, FetchedRun.done base m, view, rfl, fun _ _ => rfl⟩
    | cons site rest => simp at decoded
  | cons action remaining ih =>
    cases path with
    | nil => simp at decoded
    | cons site rest =>
      obtain ⟨atSlot, remainingPositions⟩ := positions
      have shape := List.cons.inj decoded
      have width : site.encoding.bytes.length = action.bytes := congrArg Prod.fst shape.1
      have ast : site.instruction = action.ast := congrArg Prod.snd shape.1
      have pc : m.regs.get? .PC = some (base + BitVec.ofNat 64 site.offset) := by
        rw [view.pc, wherePC, atSlot]
      obtain ⟨next, executes, nextView, memoryEq, sys⟩ := action.retired m s view
      have nextPC :
          (action.result s).pc = base + BitVec.ofNat 64 (offset + site.encoding.bytes.length) := by
        rw [Arithmetic.result_pc, wherePC, BitVec.ofNat_add, width, BitVec.add_assoc]
      have memoryNext : RAMAgrees memory next := by
        intro address mapped
        rw [memoryEq]
        exact ram address mapped
      obtain ⟨final, restRuns, finalView, endMemory, endSystem⟩ :=
        ih rest _ remainingPositions
          (fun row appears => registered row (List.mem_cons_of_mem _ appears))
          shape.2 next (action.result s) nextView (same.trans sys) nextPC memoryNext
      have headExecutes : (retireScalar site.encoding.bytes.length site.instruction).run m =
          .ok true next := by
        rw [width, ast]
        exact executes
      have fetched := fetch_step code profile bare same ram
        (registered site List.mem_cons_self) pc headExecutes
      exact ⟨final, FetchedRun.step pc fetched restRuns, finalView,
        endMemory.trans memoryEq, sys.trans endSystem⟩

theorem arithmetic_preserves (s : CPU) (r : Reg) (t0 : r ≠ 5) (t1 : r ≠ 6) :
    (arithmeticResult s).reg r = s.reg r := by
  have notFive : r ≠ 5#5 := t0
  have notSix : r ≠ 6#5 := t1
  simp [arithmeticResult, plan, Arithmetic.result, CPU.advance, CPU.put, CPU.reg, notFive, notSix]

/-- The accepted arithmetic path fetches each of the thirteen recorded
operations at the successive live PCs and leaves RAM unchanged. -/
theorem run_fetched_arithmetic (entry m : RegisterMachine) (s : CPU) (memory : Memory) (base : Addr)
    (code : CallCode entry memory base) (profile : DecodeProfile entry) (bare : BareMachine entry)
    (view : RegistersAgree m s) (same : SystemRegistersAgree entry m)
    (wherePC : s.pc = base + 12#64) (ram : RAMAgrees memory m) :
    ∃ after, FetchedRun base m imageArithmetic after ∧ RegistersAgree after (arithmeticResult s) ∧
      after.mem = m.mem ∧ SystemRegistersAgree m after := by
  apply fetch_arithmetic entry memory base code profile bare imageArithmetic plan 12
  · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, True.intro⟩
  · intro site member
    exact List.mem_of_mem_drop (List.mem_of_mem_take member)
  · exact arithmetic_sites
  · exact view
  · exact same
  · exact wherePC
  · exact ram

end Snappy.CompressSize.RISCV64

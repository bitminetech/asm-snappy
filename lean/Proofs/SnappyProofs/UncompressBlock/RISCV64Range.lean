import SnappyProofs.UncompressBlock.RISCV64Schedule
import SnappyProofs.UncompressBlock.RISCV64Control
import SnappyProofs.UncompressBlock.RISCV64RegisterSteps

noncomputable section

namespace Snappy.UncompressBlock.RISCV64

open LeanRV64D LeanRV64D.Functions SnappyProofs.RISCV64Scalar
open Snappy.ReadLength.RISCV64 (Event afterBranch afterBranchView)

inductive RangeCheck where
  | longField
  | literalInput
  | literalOutput
  | copyOffset
  | copyOutput

def RangeCheck.offset : RangeCheck → Nat
  | .longField => 52
  | .literalInput => 88
  | .literalOutput => 96
  | .copyOffset => 248
  | .copyOutput => 256

def RangeCheck.endRegister : RangeCheck → Reg
  | .longField | .literalInput => 13
  | .literalOutput | .copyOutput => 15
  | .copyOffset => 16

def RangeCheck.cursor : RangeCheck → Reg
  | .longField | .literalInput => 12
  | .literalOutput | .copyOutput => 16
  | .copyOffset => 14

def RangeCheck.request : RangeCheck → Reg
  | .longField => 7
  | .literalInput | .literalOutput | .copyOutput => 6
  | .copyOffset => 28

def RangeCheck.scratch : RangeCheck → Reg
  | .longField | .literalInput | .literalOutput => 28
  | .copyOffset | .copyOutput => 29

def RangeCheck.displacement (check : RangeCheck) : BitVec 13 :=
  BitVec.ofNat 13 (298 - (check.offset + 4))

def RangeCheck.available (check : RangeCheck) (s : CPU) : Addr :=
  s.reg check.endRegister - s.reg check.cursor

def RangeCheck.refuses (check : RangeCheck) (s : CPU) : Prop :=
  (check.available s).toNat < (s.reg check.request).toNat

instance (check : RangeCheck) (s : CPU) : Decidable (check.refuses s) :=
  inferInstanceAs (Decidable ((check.available s).toNat < (s.reg check.request).toNat))

private theorem range_encodings (check : RangeCheck) :
    AtEncoding check.offset 4 (.RTYPE (.Regidx check.cursor, .Regidx check.endRegister, .Regidx check.scratch, .SUB)) ∧
    AtEncoding (check.offset + 4) 4
      (.BTYPE (check.displacement, .Regidx check.request, .Regidx check.scratch, .BLTU)) := by
  cases check <;> exact ⟨⟨rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl⟩⟩

private theorem fail_target (check : RangeCheck) :
    BitVec.ofNat 64 (check.offset + 4) + check.displacement.signExtend 64 = 298#64 := by
  cases check <;> decide +kernel

def rangeSchedule (base : Addr) (check : RangeCheck) : List Event :=
  [scheduled base check.offset, scheduled base (check.offset + 4)]

structure RangeResult (call : Invocation) (check : RangeCheck) (before after : View) (trace : List Event) : Prop where
  length : trace.length = 2
  schedule : trace = rangeSchedule call.place.code check
  replay : ScopedPath call.place trace before.machine after.machine
  live : Live call after
  pc : after.registers.pc = call.place.code +
    (if check.refuses before.registers then 298#64 else BitVec.ofNat 64 (check.offset + 8))
  registers : after.registers = { before.registers.put check.scratch (check.available before.registers)
    with pc := after.registers.pc }
  memory : after.memory = before.memory

theorem replay_range {call : Invocation} {current : View} (check : RangeCheck)
    (entry : Entry call) (live : Live call current)
    (pc : current.registers.pc = call.place.code + BitVec.ofNat 64 check.offset) :
    ∃ next trace, RangeResult call check current next trace := by
  let counted := writeView current 4 check.scratch (check.available current.registers)
  have subtracted := replay_binary check.scratch check.endRegister check.cursor .SUB
    (range_encodings check).1 entry live pc
  have countPC : counted.registers.pc = call.place.code + BitVec.ofNat 64 (check.offset + 4) := by
    rw [writeView_pc, pc, BitVec.ofNat_add, BitVec.add_assoc]
  have target : counted.registers.pc + check.displacement.signExtend 64 = call.place.code + BitVec.ofNat 64 298 := by
    rw [countPC, BitVec.add_assoc, fail_target]
  have branched := replay_branch check.scratch check.request check.displacement .BLTU
    (range_encodings check).2 entry (current := counted) subtracted.2 countPC (evenAt entry target (by decide))
  have available : counted.registers.reg check.scratch = check.available current.registers :=
    writeView_dest _ _ _ _ (by cases check <;> decide)
  have request : counted.registers.reg check.request = current.registers.reg check.request :=
    writeView_other _ _ _ _ _ (by cases check <;> decide)
  let taken := branchTaken .BLTU (counted.registers.reg check.scratch) (counted.registers.reg check.request)
  let next : View := ⟨afterBranch counted.machine counted.registers taken (check.displacement.signExtend 64),
    afterBranchView counted.registers taken (check.displacement.signExtend 64), counted.memory⟩
  have test : taken = decide (check.refuses current.registers) := by
    unfold taken branchTaken RangeCheck.refuses
    rw [available, request]
    rfl
  have first := scheduled_at (data := []) pc (by rw [(range_encodings check).1.exact]; rfl)
  have last := scheduled_at (data := []) countPC (by rw [(range_encodings check).2.exact]; rfl)
  refine ⟨next, _, rfl, ?_, subtracted.1.append branched.1, branched.2, ?_, rfl, rfl⟩
  · rw [first, last]
    rfl
  change (if taken then counted.registers.pc + check.displacement.signExtend 64
     else counted.registers.pc + 4#64) = _
  rw [test]
  by_cases rejects : check.refuses current.registers
  · simp only [rejects, decide_true, ite_true]
    exact target
  · simp only [rejects, decide_false, Bool.false_eq_true, ite_false]
    rw [countPC, BitVec.ofNat_add, BitVec.ofNat_add, BitVec.add_assoc]
    simp only [BitVec.add_assoc]
    rfl

end Snappy.UncompressBlock.RISCV64

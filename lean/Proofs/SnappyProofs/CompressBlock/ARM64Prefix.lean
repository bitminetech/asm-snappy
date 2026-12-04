import Std.Tactic.BVDecide
import SnappyModels.CompressBlock
import SnappyProofs.ReadLength.ARM64Prefix

namespace Snappy.CompressBlock.ARM64

open Arm64

abbrev Addr := BitVec 64

def program (base : Addr) : Program :=
  .ofWords base Image.arm64Words [] noSyscalls

/-- The loader supplies all linked words, together with permission to fetch
each word at its instruction address. -/
def HasImage (base : Addr) (mem : Memory) : Prop :=
  ∀ i : Fin Image.arm64Words.length,
    let addr := base + BitVec.ofNat 64 (4 * i.val)
    addr.toNat % 4 = 0 ∧ mem.canExec addr 4 = true ∧ mem.read32 addr = Image.arm64Words[i]

theorem stepAt {base : Addr} {s : State} {index : Fin Image.arm64Words.length}
    {inst : Instr}
    (loaded : HasImage base s.mem) (running : s.status = .Running)
    (pc : s.pc = base + BitVec.ofNat 64 (4 * index.val))
    (decoded : decode Image.arm64Words[index] = some inst) :
    Step (program base) s ((program base).evalInst inst s) := by
  obtain ⟨aligned, executable, bytes⟩ := loaded index
  have fetch : (program base).fetchMem s.mem s.pc = some inst := by
    rw [pc]
    change (if (base + BitVec.ofNat 64 (4 * index.val)).toNat % 4 ≠ 0 then none
      else if !(s.mem.canExec (base + BitVec.ofNat 64 (4 * index.val)) 4) then none
      else decode (s.mem.read32 (base + BitVec.ofNat 64 (4 * index.val)))) = some inst
    rw [ite_eq_right (not_not_intro aligned)]
    simpa only [executable, Bool.not_true, Bool.false_eq_true, ite_false, bytes] using decoded
  exact .exec running fetch

/-- One successful fetch and its evaluation, retaining the exact linked
instruction index for trace and ABI proofs. -/
inductive FetchedStep (base : Addr) : State → State → Prop where
  | exec {s t : State} {index : Fin Image.arm64Words.length} {inst : Instr}
      (loaded : HasImage base s.mem) (running : s.status = .Running)
      (pc : s.pc = base + BitVec.ofNat 64 (4 * index.val))
      (decoded : decode Image.arm64Words[index] = some inst)
      (evaluated : (program base).evalInst inst s = t) : FetchedStep base s t

theorem fetchedAt {base : Addr} {s : State} {index : Fin Image.arm64Words.length}
    {inst : Instr} (loaded : HasImage base s.mem) (running : s.status = .Running)
    (pc : s.pc = base + BitVec.ofNat 64 (4 * index.val))
    (decoded : decode Image.arm64Words[index] = some inst) :
    FetchedStep base s ((program base).evalInst inst s) :=
  .exec loaded running pc decoded rfl

theorem FetchedStep.machine {base : Addr} {s t : State} (step : FetchedStep base s t) :
    Step (program base) s t := by
  cases step with
  | exec loaded running pc opcode evaluated =>
    exact evaluated ▸ stepAt loaded running pc opcode

inductive FetchedSteps (base : Addr) : State → State → Prop where
  | refl (s : State) : FetchedSteps base s s
  | step {s m t : State} (first : FetchedStep base s m) (rest : FetchedSteps base m t) :
      FetchedSteps base s t

theorem FetchedSteps.append {base : Addr} {a b c : State} :
    FetchedSteps base a b → FetchedSteps base b c → FetchedSteps base a c
  | .refl _, tail => tail
  | .step first rest, tail => .step first (rest.append tail)

theorem FetchedSteps.machine {base : Addr} {s t : State} (steps : FetchedSteps base s t) :
    Steps (program base) s t := by
  induction steps with
  | refl => exact .refl _
  | step first _ rest => exact .step first.machine rest

/-- An exact retirement count for proof paths over a specified
single-instruction relation. -/
inductive CountedPath (step : State → State → Prop) : State → State → Nat → Prop where
  | refl (s : State) : CountedPath step s s 0
  | step {s m t : State} {n : Nat} (first : step s m)
      (rest : CountedPath step m t n) : CountedPath step s t (n + 1)

theorem CountedPath.map {p q : State → State → Prop} {a b : State} {n : Nat}
    (path : CountedPath p a b n) (lift : ∀ {s t}, p s t → q s t) : CountedPath q a b n := by
  induction path with
  | refl => exact .refl _
  | step first _ rest => exact .step (lift first) rest

theorem CountedPath.append {step : State → State → Prop} {a b c : State} {n k : Nat}
    (first : CountedPath step a b n) (tail : CountedPath step b c k) :
    CountedPath step a c (n + k) := by
  induction first with
  | refl => simpa only [Nat.zero_add] using tail
  | @step s mid t n head rest ih =>
    rw [show (n + 1) + k = (n + k) + 1 by omega]
    exact .step head (ih tail)

def PathWithin (step : State → State → Prop) (a b : State) (limit : Nat) : Prop :=
  ∃ n, CountedPath step a b n ∧ n ≤ limit

theorem PathWithin.append {step : State → State → Prop} {a b c : State} {n k : Nat}
    (first : PathWithin step a b n) (tail : PathWithin step b c k) :
    PathWithin step a c (n + k) := by
  obtain ⟨i, measuredA, boundA⟩ := first
  obtain ⟨j, measuredB, boundB⟩ := tail
  exact ⟨i + j, measuredA.append measuredB, by omega⟩

theorem PathWithin.weaken {step : State → State → Prop} {s t : State} {n k : Nat}
    (path : PathWithin step s t n) (more : n ≤ k) : PathWithin step s t k := by
  obtain ⟨count, measured, fit⟩ := path
  exact ⟨count, measured, Nat.le_trans fit more⟩

theorem CountedPath.within {step : State → State → Prop} {s t : State} {n : Nat}
    (path : CountedPath step s t n) : PathWithin step s t n :=
  ⟨n, path, Nat.le_refl _⟩

theorem PathWithin.map {p q : State → State → Prop} {a b : State} {n : Nat}
    (path : PathWithin p a b n) (lift : ∀ {s t}, p s t → q s t) : PathWithin q a b n := by
  obtain ⟨count, steps, fits⟩ := path
  exact ⟨count, steps.map lift, fits⟩

abbrev CountedSteps (base : Addr) := CountedPath (FetchedStep base)
abbrev Within (base : Addr) := PathWithin (FetchedStep base)

theorem CountedSteps.fetched {base : Addr} {s t : State} {n : Nat} (steps : CountedSteps base s t n) :
    FetchedSteps base s t := by
  induction steps with
  | refl => exact .refl _
  | step first _ rest => exact .step first rest

theorem Within.fetched {base : Addr} {s t : State} {limit : Nat} (path : Within base s t limit) :
    FetchedSteps base s t := by
  obtain ⟨_, retired, _⟩ := path
  exact CountedSteps.fetched retired

private def loadDescriptor : Instr := .ldp .W64 false .x3 .x4 (.Offset .x0 0)
private def loadCursor : Instr := .ldr .W64 .X64 false .x5 (.Offset .x2 0)

def descriptor (s : State) : State :=
  ((s.writeReg64 .x3 (s.mem.read64 (s.readReg64 .x0))).writeReg64
    .x4 (s.mem.read64 (s.readReg64 .x0 + 8#64))).advancePC

def inputReady (s : State) : State :=
  ((descriptor s).writeReg64 .x5 (s.mem.read64 (s.readReg64 .x2))).advancePC

/-- The linked prefix fetches and retires the two loads that acquire the
input descriptor and caller's current output pointer. -/
theorem load_steps {base : Addr} {s : State} (loaded : HasImage base s.mem)
    (running : s.status = .Running) (pc : s.pc = base)
    (descriptorRead : s.mem.canRead (s.readReg64 .x0) 8 = true)
    (lengthRead : s.mem.canRead (s.readReg64 .x0 + 8#64) 8 = true)
    (cursorRead : s.mem.canRead (s.readReg64 .x2) 8 = true) :
    CountedSteps base s (inputReady s) 2 := by
  have first := fetchedAt (index := ⟨0, by rw [Image.arm64_size]; decide⟩) (inst := loadDescriptor)
    loaded running (by simpa using pc) (by decide +kernel)
  have evalFirst : (program base).evalInst loadDescriptor s = descriptor s := by
    simp [Program.evalInst, loadDescriptor, Arm64.execInstWithSvc,
      Arm64.checkAddrSPAligned, Arm64.checkRegSPAligned, Arm64.AddrMode.baseReg, Arm64.Reg.x0,
      Arm64.evalAddrMode, Arm64.MemWidth.bytes, descriptor, descriptorRead, lengthRead,
      Arm64.Memory.readSized, Arm64.State.writeReg]
  rw [evalFirst] at first
  have secondPC : (descriptor s).pc = base + 4#64 := by
    simp [descriptor, State.advancePC, State.writeReg64, pc]
  have second := fetchedAt (s := descriptor s) (index := ⟨1, by rw [Image.arm64_size]; decide⟩) (inst := loadCursor)
    loaded running secondPC (by decide +kernel)
  have evalSecond : (program base).evalInst loadCursor (descriptor s) = inputReady s := by
    have cursorReg : (descriptor s).readReg64 .x2 = s.readReg64 .x2 := rfl
    simp [Program.evalInst, loadCursor, Arm64.execInstWithSvc,
      Arm64.checkAddrSPAligned, Arm64.checkRegSPAligned, Arm64.AddrMode.baseReg, Arm64.Reg.x2,
      Arm64.evalAddrMode, Arm64.MemWidth.bytes, inputReady, cursorReg, show (descriptor s).mem = s.mem from rfl, cursorRead,
      Arm64.Memory.readSized, Arm64.State.writeReg]
  rw [evalSecond] at second
  exact .step first (.step second (.refl _))


private def compareLength : Instr := .addSubImm .W64 .SUBS .xzr .x4 17 false
private def branchSmall : Instr := .bCond .CC 0x2a0#64
private def branchEmpty : Instr := .cbz .W64 false .x4 0x80#64

def lengthCompared (base : Addr) (s : State) : State :=
  (program base).evalInst compareLength (inputReady s)

def smallPath (base : Addr) (s : State) : State :=
  (lengthCompared base s).setPC (base + 0x2ac#64)

/-- Counts below the initial match-search threshold follow the linked branch
to the literal-only path. This path has not touched output or scratch. -/
theorem small_steps {base : Addr} {s : State} (loaded : HasImage base s.mem)
    (running : s.status = .Running) (pc : s.pc = base)
    (descriptorRead : s.mem.canRead (s.readReg64 .x0) 8 = true)
    (lengthRead : s.mem.canRead (s.readReg64 .x0 + 8#64) 8 = true)
    (cursorRead : s.mem.canRead (s.readReg64 .x2) 8 = true)
    (small : (s.mem.read64 (s.readReg64 .x0 + 8#64)).toNat < 17) :
    CountedSteps base s (smallPath base s) 4 := by
  have prefixSteps := load_steps loaded running pc descriptorRead lengthRead cursorRead
  have readyPC : (inputReady s).pc = base + 8#64 := by
    simp [inputReady, descriptor, State.advancePC, State.writeReg64, pc, BitVec.add_assoc]
  have compare := fetchedAt (s := inputReady s) (index := ⟨2, by rw [Image.arm64_size]; decide⟩)
    (inst := compareLength) loaded running readyPC (by decide +kernel)
  have comparedPC : (lengthCompared base s).pc = base + 12#64 := by
    change (inputReady s).pc + 4#64 = _
    rw [readyPC, BitVec.add_assoc]
    rfl
  have carry : (lengthCompared base s).pstate.c = false := by
    change (evalAddSub .W64 .SUBS (s.mem.read64 (s.readReg64 .x0 + 8#64)) 17#64 none).2.get!.c = false
    rw [Snappy.ReadLength.ARM64.compare_carry]
    exact decide_eq_false (by simp; omega)
  have branch := fetchedAt (s := lengthCompared base s) (index := ⟨3, by rw [Image.arm64_size]; decide⟩)
    (inst := branchSmall) loaded running comparedPC (by decide +kernel)
  have evalBranch : (program base).evalInst branchSmall (lengthCompared base s) = smallPath base s := by
    change (if !(lengthCompared base s).pstate.c then
      (lengthCompared base s).setPC ((lengthCompared base s).pc + 0x2a0#64)
      else (lengthCompared base s).advancePC) = _
    rw [carry, comparedPC, BitVec.add_assoc]
    rfl
  rw [evalBranch] at branch
  exact CountedPath.append prefixSteps (.step compare (.step branch (.refl _)))


def emptyMemory (s : State) : Memory :=
  s.mem.write64 (s.readReg64 .x2) (s.mem.read64 (s.readReg64 .x2))

/-- The cursor slot, continuation and stack pointer are live throughout
the leaf's literal payload path. -/
structure ReturnContext (before after : State) : Prop where
  cursor : after.readReg64 .x2 = before.readReg64 .x2
  link : after.readReg64 .lr = before.readReg64 .lr
  stack : after.sp = before.sp

theorem ReturnContext.trans {a b c : State} (ab : ReturnContext a b) (bc : ReturnContext b c) :
    ReturnContext a c :=
  ⟨bc.cursor.trans ab.cursor, bc.link.trans ab.link, bc.stack.trans ab.stack⟩

private def clearLiteralStart : Instr := .moveWide .W64 .MOVZ .x9 0 0
private def setLiteralEnd : Instr := .logicalShift .W64 .ORR .x10 .xzr .x4 .LSL 0
private def countLiteral : Instr := .addSubShift .W64 .SUB .x16 .x10 .x9 .LSL 0
private def decrementLiteral : Instr := .addSubImm .W64 .SUB .x16 .x16 1 false

/-- Before the literal-width check, the small nonempty path has placed
the literal's length minus one in x16 without changing memory. -/
theorem small_literal_count {base : Addr} {s : State} (loaded : HasImage base s.mem)
    (running : s.status = .Running) (pc : s.pc = base)
    (descriptorRead : s.mem.canRead (s.readReg64 .x0) 8 = true)
    (lengthRead : s.mem.canRead (s.readReg64 .x0 + 8#64) 8 = true)
    (cursorRead : s.mem.canRead (s.readReg64 .x2) 8 = true)
    (small : (s.mem.read64 (s.readReg64 .x0 + 8#64)).toNat < 17)
    (nonzero : s.mem.read64 (s.readReg64 .x0 + 8#64) ≠ 0) :
    ∃ st, CountedSteps base s st 9 ∧ st.pc = base + 0x2c0#64 ∧ st.mem = s.mem ∧
      st.readReg64 .x9 = 0 ∧ st.readReg64 .x10 = s.mem.read64 (s.readReg64 .x0 + 8#64) ∧
      st.readReg64 .x16 = s.mem.read64 (s.readReg64 .x0 + 8#64) - 1 ∧
      st.readReg64 .x5 = s.mem.read64 (s.readReg64 .x2) ∧ st.status = .Running ∧
      st.readReg64 .x3 = s.mem.read64 (s.readReg64 .x0) ∧ ReturnContext s st := by
  let start := smallPath base s
  let count := s.mem.read64 (s.readReg64 .x0 + 8#64)
  let litStart := start.advancePC
  let cleared := (litStart.writeReg64 .x9 0).advancePC
  let endSet := (cleared.writeReg64 .x10 count).advancePC
  let counted := (endSet.writeReg64 .x16 count).advancePC
  let decremented := (counted.writeReg64 .x16 (count - 1)).advancePC
  have toSmall := small_steps loaded running pc descriptorRead lengthRead cursorRead small
  have jump := fetchedAt (s := start) (index := ⟨171, by rw [Image.arm64_size]; decide⟩)
    (inst := branchEmpty) loaded running rfl (by decide +kernel)
  have evalJump : (program base).evalInst branchEmpty start = litStart := by
    change (if count == 0 then start.setPC (start.pc + 0x80#64) else start.advancePC) = _
    rw [beq_eq_false_iff_ne.mpr nonzero]
    rfl
  rw [evalJump] at jump
  have litPC : litStart.pc = base + 0x2b0#64 := by
    change base + 0x2ac#64 + 4#64 = _
    rw [BitVec.add_assoc]
    rfl
  have clear : FetchedStep base litStart cleared :=
    fetchedAt (s := litStart) (index := ⟨172, by rw [Image.arm64_size]; decide⟩)
      (inst := clearLiteralStart) loaded running litPC (by decide +kernel)
  have clearedPC : cleared.pc = base + 0x2b4#64 := by
    change litStart.pc + 4#64 = _
    rw [litPC, BitVec.add_assoc]
    rfl
  have setEnd := fetchedAt (s := cleared) (index := ⟨173, by rw [Image.arm64_size]; decide⟩)
    (inst := setLiteralEnd) loaded running clearedPC (by decide +kernel)
  have evalEnd : (program base).evalInst setLiteralEnd cleared = endSet := by
    change (cleared.writeReg64 .x10 (0#64 ||| (count <<< 0))).advancePC = _
    simp [endSet]
  rw [evalEnd] at setEnd
  have endPC : endSet.pc = base + 0x2b8#64 := by
    change cleared.pc + 4#64 = _
    rw [clearedPC, BitVec.add_assoc]
    rfl
  have difference := fetchedAt (s := endSet) (index := ⟨174, by rw [Image.arm64_size]; decide⟩)
    (inst := countLiteral) loaded running endPC (by decide +kernel)
  have evalDifference : (program base).evalInst countLiteral endSet = counted := by
    change (endSet.writeReg64 .x16 (evalAddSub .W64 .SUB count (0#64 <<< 0) none).1).advancePC = _
    have value : (evalAddSub .W64 .SUB count (0#64 <<< 0) none).1 = count := by
      simp only [evalAddSub, AddWithCarry64]
      bv_normalize
    rw [value]
  rw [evalDifference] at difference
  have countedPC : counted.pc = base + 0x2bc#64 := by
    change endSet.pc + 4#64 = _
    rw [endPC, BitVec.add_assoc]
    rfl
  have decrement := fetchedAt (s := counted) (index := ⟨175, by rw [Image.arm64_size]; decide⟩)
    (inst := decrementLiteral) loaded running countedPC (by decide +kernel)
  have evalDecrement : (program base).evalInst decrementLiteral counted = decremented := by
    change (counted.writeReg64 .x16 (evalAddSub .W64 .SUB count 1 none).1).advancePC = _
    have value : (evalAddSub .W64 .SUB count 1 none).1 = count - 1 := by
      simp only [evalAddSub, AddWithCarry64]
      bv_normalize
    rw [value]
  rw [evalDecrement] at decrement
  have finalPC : decremented.pc = base + 0x2c0#64 := by
    change counted.pc + 4#64 = _
    rw [countedPC, BitVec.add_assoc]
    rfl
  exact ⟨decremented, CountedPath.append toSmall (.step jump (.step clear (.step setEnd
    (.step difference (.step decrement (.refl _)))))), finalPC, rfl, rfl, rfl, rfl, rfl, running, rfl, ⟨rfl, rfl, rfl⟩⟩

end Snappy.CompressBlock.ARM64

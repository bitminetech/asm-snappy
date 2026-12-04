import SnappyProofs.Uncompress.ARM64Expected
import SnappyProofs.UncompressBlock.ARM64MetadataTrace

namespace Snappy.Uncompress.ARM64

open Arm64
open Snappy.UncompressBlock.ARM64 (Address TracedSteps AtLocalInstruction CallEntry sourceSpan outputSpan
  sourceBase sourceSize outputBase outputSize CodeByte successors evaluated_next LocalPC)

def wipeScratch8 (cpu : State) : State := cpu.writeReg64 (.gpr 8) 0

private def beforeScratch (index : Nat) : Bool := index ≤ 8 || 89 ≤ index

private def scratchPrefix : List (Nat × Instr) :=
  [(0, .ldp .W64 false (.gpr 2) (.gpr 3) (.Offset (.gpr 0) 0)),
   (1, .addSubShift .W64 .ADD (.gpr 3) (.gpr 2) (.gpr 3) .LSL 0),
   (2, .ldp .W64 false (.gpr 4) (.gpr 5) (.Offset (.gpr 1) 0)),
   (3, .addSubShift .W64 .ADD (.gpr 5) (.gpr 4) (.gpr 5) .LSL 0),
   (4, .logicalShift .W64 .ORR (.gpr 6) .xzr (.gpr 4) .LSL 0),
   (5, .addSubShift .W64 .SUBS .xzr (.gpr 2) (.gpr 3) .LSL 0),
   (6, .bCond .CS 332),
   (7, .ldr .W32 .B8 false (.gpr 7) (.PostIndex (.gpr 2) 1)),
   (8, .logicalImm .W32 .ANDS (.gpr 8) (.gpr 7) 0x0000000300000003),
   (89, .addSubShift .W64 .SUBS .xzr (.gpr 6) (.gpr 5) .LSL 0),
   (90, .bCond .NE 12),
   (91, .moveWide .W64 .MOVZ (.gpr 0) 0 0),
   (92, .ret (.gpr 30)),
   (93, .moveWide .W64 .MOVZ (.gpr 0) 2 0),
   (94, .ret (.gpr 30))]

private theorem beforeScratch_code (index : Fin 95) (before : beforeScratch index.val = true) :
    ∃ inst, Snappy.UncompressBlock.ARM64.decoded index.val = some inst ∧ (index.val, inst) ∈ scratchPrefix := by
  have all : ∀ i : Fin 95, beforeScratch i.val →
      (Snappy.UncompressBlock.ARM64.decoded i.val).any (fun inst => scratchPrefix.contains (i.val, inst)) = true := by decide +kernel
  have result := all index before
  cases selected : Snappy.UncompressBlock.ARM64.decoded index.val with
  | none => simp [selected] at result
  | some inst =>
    exact ⟨inst, rfl, List.contains_iff_mem.mp (by simpa [selected] using result)⟩

private theorem beforeScratch_next {index next : Nat} (within : index < 95)
    (before : beforeScratch index = true) (keepsOld : index ≠ 8) (edge : next ∈ successors index) :
    beforeScratch next = true := by
  have all : ∀ i : Fin 95, beforeScratch i.val → i.val ≠ 8 →
      (successors i.val).all beforeScratch = true := by decide +kernel
  exact List.all_eq_true.mp (all ⟨index, within⟩ before keepsOld) next edge

private def blockProgram (base : Addr) := Snappy.UncompressBlock.ARM64.program base

set_option maxHeartbeats 5000000 in
set_option linter.unusedSimpArgs false in
private theorem wipe_evaluates (base : Addr) (s : State) {index : Nat} {instruction : Instr}
    (known : (index, instruction) ∈ scratchPrefix) :
    (blockProgram base).evalInst instruction (wipeScratch8 s) =
      if index = 8 then (blockProgram base).evalInst instruction s else
        wipeScratch8 ((blockProgram base).evalInst instruction s) := by
  simp only [scratchPrefix, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at known
  rcases known with all | all | all | all | all | all | all | all | all | all | all | all | all | all | all
  all_goals
    obtain ⟨rfl, rfl⟩ := all
    simp [blockProgram, Program.evalInst, execInstWithSvc, execAddSubImm, execAddSubShift,
      execLogicalShift, execLogicalImm, execMoveWide, wipeScratch8, evalAddrMode, checkAddrSPAligned,
      checkRegSPAligned, AddrMode.baseReg, State.readReg, State.readReg32, State.readReg64, State.writeReg,
      State.writeReg64, State.setPState, State.setPC, State.advancePC, State.setStatus, RegFile.read,
      RegFile.write, shiftVal, shift64, Memory.readSized, MemWidth.bytes, evalLogical, evalAddSub]
    all_goals
      repeat' first | rfl | split
      all_goals
        try dsimp only
        congr 2
        funext register
        by_cases scratch : register = 8#5 <;> simp [scratch]

private theorem wipe_accesses (s : State) {index : Nat} {instruction : Instr}
    (known : (index, instruction) ∈ scratchPrefix) :
    Snappy.UncompressBlock.ARM64.instructionAccess (wipeScratch8 s) instruction =
      Snappy.UncompressBlock.ARM64.instructionAccess s instruction := by
  simp only [scratchPrefix, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at known
  rcases known with all | all | all | all | all | all | all | all | all | all | all | all | all | all | all
  all_goals
    obtain ⟨_, rfl⟩ := all
    simp [Snappy.UncompressBlock.ARM64.instructionAccess, wipeScratch8, evalAddrMode,
      State.writeReg64, State.readReg64, RegFile.write, RegFile.read]

private theorem wipe_steps {base : Addr} {first final : State} {n : Nat} {trace : List Access}
    (run : TracedSteps base n trace first final)
    (before : ∀ i < 95, first.pc = base + BitVec.ofNat 64 (4 * i) → beforeScratch i = true)
    (returnOutside : ¬ LocalPC base (first.readReg64 .lr))
    (finished : final.status = .Running) :
    ∃ result, TracedSteps base n trace (wipeScratch8 first) result ∧
      result.pc = final.pc ∧ result.status = final.status := by
  induction run with
  | done s => exact ⟨wipeScratch8 s, .done _, rfl, rfl⟩
  | @step s f instruction count rows location running fetched rest ih =>
    obtain ⟨index, inside, pc, word⟩ := location
    have phase := before index inside pc
    obtain ⟨actual, decodedAt, member⟩ := beforeScratch_code ⟨index, inside⟩ phase
    have eq := Option.some.inj (word.symm.trans decodedAt)
    subst actual
    have effect := wipe_evaluates base s member
    have sameAccess := wipe_accesses s member
    have active : ((blockProgram base).evalInst instruction s).status = .Running := by
      cases rest with
      | done => exact finished
      | step _ alive _ _ => exact alive
    have link := (TracedSteps.step ⟨index, inside, pc, word⟩ running fetched
      (.done _)).preservesAbi.link
    by_cases used : index = 8
    · rw [ite_eq_left used] at effect
      have next := TracedSteps.step (first := wipeScratch8 s) ⟨index, inside, pc, word⟩ running fetched
        (effect.symm ▸ rest)
      rw [sameAccess] at next
      exact ⟨f, next, rfl, rfl⟩
    · rw [ite_eq_right used] at effect
      have forward : ∀ i < 95, ((blockProgram base).evalInst instruction s).pc =
          base + BitVec.ofNat 64 (4 * i) → beforeScratch i = true := by
        intro i hi after
        have modeled := evaluated_next inside word pc active
        unfold Snappy.UncompressBlock.ARM64.ModeledNext at modeled
        split at modeled
        next reg =>
          have ret : reg = .lr := by
            simp [scratchPrefix] at member
            rcases member with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rfl
          subst reg
          change ((blockProgram base).evalInst (.ret .lr) s).pc = s.readReg64 .lr at modeled
          rw [after] at modeled
          exact False.elim (returnOutside ⟨4 * i, by change 4 * i < 380; omega, modeled.symm⟩)
        next =>
          obtain ⟨k, edge, exactPC⟩ := modeled
          have offsets := (BitVec.add_right_inj base).mp (after.symm.trans exactPC)
          have kb := (Snappy.UncompressBlock.ARM64.successors_rank ⟨index, inside⟩ k edge).1
          have nums := congrArg BitVec.toNat offsets
          simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 4 * i < 2 ^ 64),
            Nat.mod_eq_of_lt (by omega : 4 * k < 2 ^ 64)] at nums
          have same : i = k := by omega
          subst k
          exact beforeScratch_next inside phase used edge
      obtain ⟨result, tail, endPC, live⟩ := ih forward (link.symm ▸ returnOutside) finished
      have next := TracedSteps.step (first := wipeScratch8 s) ⟨index, inside, pc, word⟩ running fetched
        (effect.symm ▸ tail)
      rw [sameAccess] at next
      exact ⟨result, next, endPC, live⟩

theorem scratch_entry {s : State} (entry : CallEntry s) : CallEntry (wipeScratch8 s) := by
  exact ⟨entry.running, entry.image, entry.codeExtent, entry.sourceSpanAligned, entry.outputSpanAligned,
    entry.sourceSpanExtent, entry.outputSpanExtent, entry.sourceSpanReadable, entry.outputSpanReadable,
    entry.sourceExtent, entry.outputExtent, entry.sourceReadable, entry.outputReadable, entry.outputWritable,
    entry.outputSeparate, entry.stackAligned, entry.linkAligned, entry.linkExecutable, entry.linkOutside⟩

theorem scratch_trace {s finish : State} {count : Nat} {trace : List Access}
    (entry : CallEntry s) (run : Snappy.UncompressBlock.ARM64.CompletedRun s finish count trace) :
    ∃ shadow, Snappy.UncompressBlock.ARM64.CompletedRun (wipeScratch8 s) shadow count trace := by
  have start : ∀ i < 95, s.pc = s.pc + BitVec.ofNat 64 (4 * i) → beforeScratch i = true := by
    intro i within pc
    have offsets := (BitVec.add_right_inj s.pc).mp ((BitVec.add_zero s.pc).trans pc)
    have nat := congrArg BitVec.toNat offsets
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 4 * i < 2 ^ 64)] at nat
    have zero : i = 0 := by omega
    subst i
    decide +kernel
  obtain ⟨_, closes, _⟩ := Snappy.UncompressBlock.ARM64.completed_correct entry run
  obtain ⟨shadow, replay, returned, _⟩ := wipe_steps run.1 start entry.linkOutside closes.2.1
  exact ⟨shadow, replay, returned.trans run.2⟩

end Snappy.Uncompress.ARM64

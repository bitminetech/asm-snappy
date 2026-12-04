import SnappyProofs.Uncompress.ARM64Callees
import SnappyProofs.Uncompress.ARM64Invocation
import SnappyProofs.ReadLength.ARM64Access

namespace Snappy.Uncompress.ARM64

open Arm64
open Snappy.ReadLength.ARM64 (Region)

def InImage (region : Region) (pc : Addr) : Prop := ∃ site, 4 * site + 4 ≤ region.size ∧
  pc = region.base + BitVec.ofNat 64 (4 * site)

def CodePC (s : Invocation) (pc : Addr) : Prop :=
  InImage (wrapperRegion s) pc ∨ InImage (readerRegion s) pc ∨ InImage (decoderRegion s) pc

/-- Executable, counted steps that use the active memory mapping and record
the effective memory accesses. Each fetch belongs to one of the three fully
local symbol images linked into this routine. -/
inductive ActualPath (s : Invocation) : Nat → List Access → State → State → Prop where
  | stop (state : State) : ActualPath s 0 [] state state
  | step {first final : State} {n : Nat} {events : List Access} {instruction : Instr}
      (localPC : CodePC s first.pc) (running : first.status = .Running)
      (fetch : (program s.cpu.pc).fetchMem first.mem first.pc = some instruction)
      (tail : ActualPath s n events ((program s.cpu.pc).evalInst instruction first) final) :
      ActualPath s (n + 1) (instructionAccess first instruction ++ events) first final

theorem ActualPath.append {s : Invocation} {n m : Nat} {first second : List Access}
    {st middle last : State} (head : ActualPath s n first st middle)
    (tail : ActualPath s m second middle last) : ActualPath s (n + m) (first ++ second) st last := by
  induction head with
  | stop _ => simpa only [Nat.zero_add, List.nil_append] using tail
  | step site running fetched _ rest =>
    simpa only [Nat.succ_add, List.append_assoc] using ActualPath.step site running fetched (rest tail)

theorem ActualPath.deterministic {s : Invocation} {first left right : State}
    {n m : Nat} {x y : List Access} (l : ActualPath s n x first left)
    (r : ActualPath s m y first right) (outLeft : ¬ CodePC s left.pc) (outRight : ¬ CodePC s right.pc) :
    left = right ∧ n = m ∧ x = y := by
  induction l generalizing m y right with
  | stop state =>
    cases r with
    | stop => exact ⟨rfl, rfl, rfl⟩
    | step wherePC _ _ _ => exact False.elim (outLeft wherePC)
  | @step state _ n x instruction localPC running fetched tail ih =>
    cases r with
    | stop => exact False.elim (outRight localPC)
    | step _ _ another rightTail =>
      have same := Option.some.inj (fetched.symm.trans another)
      subst_vars
      obtain ⟨final, count, trace⟩ := ih rightTail outLeft outRight
      exact ⟨final, congrArg (· + 1) count, by rw [trace]⟩

theorem wrapper_path {s : Invocation} {n : Nat} {events : List Access} {first final : State}
    (steps : WrapperSteps s.cpu.pc n events first final) : ActualPath s n events first final := by
  induction steps with
  | rest state => exact .stop state
  | @take first _ _ _ instruction site wherePC decode loaded running _ ih =>
    have localPC : CodePC s first.pc := .inl ⟨site.val, by
      change 4 * site.val + 4 ≤ (4 * Image.arm64Words.length)
      have inside := site.isLt
      omega, wherePC⟩
    have fetched : (program s.cpu.pc).fetchMem first.mem first.pc = some instruction := by
      rw [wherePC, fetch loaded site, decode]
    exact .step localPC running fetched ih

private theorem decoder_project (i : Nat) (valid : i < 95) (s : State) (instruction : Instr)
    (decoded : Snappy.UncompressBlock.ARM64.decoded i = some instruction) :
    instructionAccess s instruction = Snappy.UncompressBlock.ARM64.instructionAccess s instruction := by
  let classify (instruction : Instr) :=
    match instruction with | .stp .. => false | _ => true
  have accepted : ∀ index : Fin 95,
      (Snappy.UncompressBlock.ARM64.decoded index.val).any classify = true := by
    decide +kernel
  have known := accepted ⟨i, valid⟩
  change (Snappy.UncompressBlock.ARM64.decoded i).any classify = true at known
  rw [decoded] at known
  cases instruction <;> simp [classify, instructionAccess] at known ⊢

theorem block_path {s : Invocation} {steps : Nat} {events : List Access} {first final : State}
    (run : Snappy.UncompressBlock.ARM64.TracedSteps (blockBase s.cpu.pc) steps events first final) :
    ActualPath s steps events first final := by
  induction run with
  | done state => exact .stop state
  | @step first _ instruction _ _ position running loaded _ ih =>
    obtain ⟨i, inside, wherePC, decoded⟩ := position
    have localPC : CodePC s first.pc := .inr (.inr ⟨i, by change 4 * i + 4 ≤ 380; omega, wherePC⟩)
    rw [← decoder_project i inside first instruction decoded]
    exact ActualPath.step localPC running loaded ih

private def readerCompatible : Instr → Bool
  | .str .. => false
  | _ => true

private theorem reader_projection (state : State) (inst : Instr) (event : ReaderEvent)
    (supported : readerCompatible inst = true) (pc : event.pc = state.pc)
    (reads : event.reads = Snappy.ReadLength.ARM64.decodedReads state inst)
    (writes : event.writes = Snappy.ReadLength.ARM64.decodedWrites state inst) :
    readerAccess event = instructionAccess state inst := by
  unfold readerAccess
  rw [pc, reads, writes]
  cases inst <;> try rfl
  case str => cases supported
  case ldp width signed _ _ _ => cases width <;> cases signed <;> rfl
  case stp width _ _ _ => cases width <;> rfl

theorem reader_path {s : Invocation} {events : List ReaderEvent} {first final : State}
    (trace : Snappy.ReadLength.ARM64.Path (readerBase s.cpu.pc) events first final) :
    ActualPath s events.length (events.flatMap readerAccess) first final := by
  induction trace with
  | refl state => exact .stop state
  | @step event trail first middle final retired _ tail =>
    obtain ⟨instObserved, fetchedObserved, pc, _, reads, writes⟩ := retired.traceMatches
    obtain ⟨index, inst, wherePC, fetched, decoded, effect, _⟩ := retired.instruction
    have same := Option.some.inj (fetchedObserved.symm.trans fetched)
    subst instObserved
    have valid : ∀ site : Fin Snappy.ReadLength.Image.arm64Words.length,
        (decode Snappy.ReadLength.Image.arm64Words[site]).any readerCompatible = true := by
      decide +kernel
    have supported := valid index
    rw [decoded] at supported
    have accesses := reader_projection first inst event supported pc reads writes
    have within : index.val < 24 := index.isLt
    have localPC : CodePC s first.pc := .inr (.inl ⟨index.val, by
      change 4 * index.val + 4 ≤ 96
      omega, wherePC⟩)
    have running : first.status = .Running := by cases retired.actual <;> assumption
    subst middle
    rw [List.flatMap_cons, accesses]
    exact ActualPath.step localPC running fetched tail

theorem return_external {s : Invocation} (entry : Entry s) :
    ¬ CodePC s (s.cpu.readReg64 .lr) := by
  have outside : ∀ region ∈ [wrapperRegion s, readerRegion s, decoderRegion s],
      region.valid → ¬ InImage region (s.cpu.readReg64 .lr) := by
    intro region member valid
    rintro ⟨site, inside, pc⟩
    refine entry.linkOutside region member ?_
    rw [pc]
    exact Snappy.ReadLength.ARM64.containsOffset (i := 4 * site) (width := 4) valid inside (by decide)
  intro wherePC
  rcases wherePC with wrapper | reader | decoder
  · exact outside (wrapperRegion s) (by simp) (entry.valid _ (by simp [immutableRegions])) wrapper
  · exact outside (readerRegion s) (by simp) (entry.valid _ (by simp [immutableRegions])) reader
  · exact outside (decoderRegion s) (by simp) (entry.valid _ (by simp [immutableRegions])) decoder

end Snappy.Uncompress.ARM64

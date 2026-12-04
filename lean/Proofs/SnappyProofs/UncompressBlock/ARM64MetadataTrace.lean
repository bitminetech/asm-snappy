import SnappyProofs.UncompressBlock.ARM64Feed
import SnappyProofs.UncompressBlock.ARM64Successor
import SnappyProofs.UncompressBlock.ARM64Complete

namespace Snappy.UncompressBlock.ARM64

open Arm64

private theorem word_count (site : Nat) (instruction : Instr) (left right : State) :
    (publicWords site left instruction).length = (publicWords site right instruction).length := by
  cases instruction <;> try rfl
  case ldr => by_cases hidden : payloadLoad site = true <;> simp [publicWords, hidden]

def LocalPC (base pc : Address) : Prop := Region base (4 * Image.arm64Words.length) pc

private theorem address_in_image (base : Address) {index : Nat} (inside : index < 95) :
    LocalPC base (base + BitVec.ofNat 64 (4 * index)) :=
  ⟨4 * index, by change 4 * index < 4 * 95; omega, rfl⟩

private theorem same_site {base : Address} {left right : Nat} (leftIn : left < 95) (rightIn : right < 95)
    (address : base + BitVec.ofNat 64 (4 * left) = base + BitVec.ofNat 64 (4 * right)) : left = right := by
  have offsets := congrArg BitVec.toNat ((BitVec.add_right_inj base).mp address)
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 4 * left < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : 4 * right < 2 ^ 64)] at offsets
  omega

private theorem link_register {site : Nat} {register : Reg} (inside : site < 95)
    (decodedAt : decoded site = some (.ret register)) : register = .gpr 30 := by
  have checked := permitted_image ⟨site, inside⟩
  simp only [decodedAt, Option.map_some, Option.some.injEq, permitted] at checked
  cases register with
  | sp | xzr => contradiction
  | gpr n =>
    change (n == 30#5) = true at checked
    exact congrArg Reg.gpr (beq_iff_eq.mp checked)

private theorem local_liveness_after {base : Address} {site : Nat} {instruction : Instr}
    {left right : State} (inside : site < 95) (decodedAt : decoded site = some instruction)
    (pc : left.pc = base + BitVec.ofNat 64 (4 * site))
    (leftOK : ((program base).evalInst instruction left).status = .Running)
    (link : ¬ LocalPC base (left.readReg64 (.gpr 30)))
    (same : SameControl site left right)
    (results : AgreesAfter left right ((program base).evalInst instruction left)
      ((program base).evalInst instruction right) (writesReg instruction) (payloadDest site instruction)) :
    ∀ next < 95, ((program base).evalInst instruction left).pc = base + BitVec.ofNat 64 (4 * next) →
      SameControl next ((program base).evalInst instruction left) ((program base).evalInst instruction right) := by
  intro next nextIn actualPC
  refine ⟨results.pc, results.flags, fun register needed => ?_⟩
  have modeled := evaluated_next inside decodedAt pc leftOK
  have classification := permitted_image ⟨site, inside⟩
  have allowed : permitted instruction = true := by simpa [decodedAt] using classification
  have edge : next ∈ successors site := by
    cases local_instruction_of_permitted allowed
    case ret reg =>
      have actual := link_register inside decodedAt
      change ((program base).evalInst (.ret reg) left).pc = left.readReg64 reg at modeled
      subst reg
      rw [actualPC] at modeled
      exact (link (modeled ▸ address_in_image base nextIn)).elim
    all_goals
      obtain ⟨target, edge, targetPC⟩ := modeled
      have targetIn := (successors_rank ⟨site, inside⟩ target edge).1
      have equal := same_site nextIn targetIn (actualPC.symm.trans targetPC)
      exact equal.symm ▸ edge
  apply results.read register
  · intro secret
    have dead := image_payload_dead inside decodedAt edge secret
    rw [needed] at dead
    cases dead
  · intro unwritten
    exact same.read register (image_inherited_control inside decodedAt edge register needed unwritten)

private theorem returnsOutside_inherited {base : Address} {site : Nat} {state : State} {instruction : Instr}
    (inside : site < 95) (pc : state.pc = base + BitVec.ofNat 64 (4 * site))
    (decodedAt : decoded site = some instruction) (running : state.status = .Running)
    (fetched : (program base).fetchMem state.mem state.pc = some instruction)
    (outside : ¬ LocalPC base (state.readReg64 (.gpr 30))) :
    ¬ LocalPC base (((program base).evalInst instruction state).readReg64 (.gpr 30)) := by
  have step := TracedSteps.step ⟨site, inside, pc, decodedAt⟩ running fetched (.done _)
  rw [step.preservesAbi.link]
  exact outside

/-- Equal encoding metadata forces equal architectural traces even when
literal input values and the bytes read from the output differ. -/
theorem MetadataRun.sameTrace {base : Address} {left right leftFinal rightFinal : State}
    {leftSteps rightSteps : Nat} {leftTrace rightTrace : List Access}
    {leftWords rightWords : List Address}
    (leftRun : MetadataRun base leftSteps leftTrace leftWords left leftFinal)
    (rightRun : MetadataRun base rightSteps rightTrace rightWords right rightFinal)
    (words : leftWords = rightWords) (pcEq : left.pc = right.pc)
    (controls : ∀ site < 95, left.pc = base + BitVec.ofNat 64 (4 * site) → SameControl site left right)
    (leftLive : leftFinal.status = .Running) (rightLive : rightFinal.status = .Running)
    (leftOut : ¬ LocalPC base leftFinal.pc) (rightOut : ¬ LocalPC base rightFinal.pc)
    (leftLink : ¬ LocalPC base (left.readReg64 (.gpr 30))) :
    leftSteps = rightSteps ∧ leftTrace = rightTrace := by
  induction leftRun generalizing right rightFinal rightSteps rightTrace rightWords with
  | done =>
    cases rightRun with
    | done => exact ⟨rfl, rfl⟩
    | step inside pc _ _ _ _ =>
      exact (leftOut ((pcEq.trans pc).symm ▸ address_in_image base inside)).elim
  | @step site state final instruction steps trace head inside pc decodedAt running fetched rest ih =>
    cases rightRun with
    | done =>
      exact (rightOut ((pcEq.symm.trans pc).symm ▸ address_in_image base inside)).elim
    | @step otherSite otherState otherEnd otherInstruction otherSteps otherTrace otherWords otherIn otherPC otherDecoded
        otherRunning otherFetched otherRest =>
      have siteEq := same_site inside otherIn (pc.symm.trans (pcEq.trans otherPC))
      subst otherSite
      have instructionEq := Option.some.inj (decodedAt.symm.trans otherDecoded)
      subst otherInstruction
      have same := controls site inside pc
      have firstCount := word_count site instruction state right
      have headWords := List.append_inj_left words firstCount
      have remainingWords := List.append_inj_right words firstCount
      have leftOK := rest.traced.start_running leftLive
      have rightOK := otherRest.traced.start_running rightLive
      have effects := equal_control_effect inside decodedAt same leftOK rightOK headWords
      have inherited := local_liveness_after inside decodedAt pc leftOK leftLink same effects
      have nextLink := returnsOutside_inherited inside pc decodedAt running fetched leftLink
      obtain ⟨counts, traces⟩ := ih otherRest remainingWords effects.pc inherited leftLive rightLive leftOut rightOut nextLink
      exact ⟨congrArg (· + 1) counts, by rw [same.accesses inside decodedAt, traces]⟩

end Snappy.UncompressBlock.ARM64

import SnappyProofs.UncompressBlock.ARM64Feed
import SnappyProofs.UncompressBlock.ARM64Successor

namespace Snappy.UncompressBlock.ARM64

open Arm64

def metadataSite (index : Nat) : Bool := [0, 2, 7, 21, 53, 63, 67].contains index

private theorem feed_site_check :
    ∀ index : Fin 95, ((decoded index.val).map (fun instruction =>
      (match instruction with
        | .ldp _ _ _ _ _ => true
        | .ldr _ _ _ _ _ => !payloadLoad index.val
        | _ => false) == metadataSite index.val)).getD false = true := by
  decide +kernel

theorem silent_instruction {index : Nat} {instruction : Instr} (inside : index < 95)
    (decodedAt : decoded index = some instruction) (quiet : metadataSite index = false)
    (state : State) : publicWords index state instruction = [] := by
  have check := feed_site_check ⟨index, inside⟩
  simp only [decodedAt, Option.map_some, Option.getD_some, beq_iff_eq, quiet] at check
  cases instruction <;> try rfl
  case ldp => contradiction
  case ldr =>
    have payload : payloadLoad index = true := by
      cases hidden : payloadLoad index <;> simp [hidden] at check ⊢
    simp [publicWords, payload]

/-- Every permitted control successor within this short segment either
stays silent or is reached only after the segment's last instruction. -/
def silentSites (index : Nat) : Nat → Bool
  | 0 => true
  | count + 1 => !metadataSite index &&
    (if count = 0 then true else !(successors index).isEmpty && (successors index).all (fun next => silentSites next count))

private theorem sites_equal {base : Address} {left right : Nat} (leftIn : left < 95) (rightIn : right < 95)
    (address : base + BitVec.ofNat 64 (4 * left) = base + BitVec.ofNat 64 (4 * right)) : left = right := by
  have offsets := congrArg BitVec.toNat ((BitVec.add_right_inj base).mp address)
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 4 * left < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : 4 * right < 2 ^ 64)] at offsets
  omega

theorem TracedSteps.silent {base : Address} {index count : Nat} {start final : State} {trace : List Access}
    (execution : TracedSteps base count trace start final) (live : final.status = .Running)
    (scope : index < 95) (pc : start.pc = base + BitVec.ofNat 64 (4 * index))
    (quiet : silentSites index count = true) :
    MetadataRun base count trace [] start final := by
  induction execution generalizing index with
  | done => exact .done _
  | @step state endState instruction count tail site running fetched rest ih =>
    obtain ⟨actual, inside, sitePC, decodedAt⟩ := site
    have currentIndex := sites_equal scope inside (pc.symm.trans sitePC)
    subst actual
    simp only [silentSites, Bool.and_eq_true] at quiet
    have quietSite : metadataSite index = false := by
      cases h : metadataSite index <;> simp [h] at quiet ⊢
    have word := silent_instruction scope decodedAt quietSite state
    by_cases finished : count = 0
    · subst count
      cases rest
      have step := MetadataRun.step scope pc decodedAt running fetched (.done _)
      simpa only [word, List.nil_append] using step
    · rw [ite_eq_right finished, Bool.and_eq_true, List.all_eq_true] at quiet
      have stepOK := rest.start_running live
      have modeled := evaluated_next scope decodedAt pc stepOK
      have allowed : permitted instruction = true := by
        have check := permitted_image ⟨index, scope⟩
        simpa [decodedAt] using check
      have next : ∃ next ∈ successors index,
          ((program base).evalInst instruction state).pc = base + BitVec.ofNat 64 (4 * next) := by
        cases local_instruction_of_permitted allowed
        case ret => simp [successors, decodedAt] at quiet
        all_goals exact modeled
      obtain ⟨next, member, nextPC⟩ := next
      have nextIn := (successors_rank ⟨index, scope⟩ next member).1
      have nextRun := ih live nextIn nextPC (quiet.2.2 next member)
      have step := MetadataRun.step scope pc decodedAt running fetched nextRun
      simpa only [word, List.nil_append] using step

theorem MetadataRun.singleSilent {base : Address} {state : State} {index : Nat} {instruction : Instr}
    (inside : index < 95) (decodedAt : decoded index = some instruction)
    (running : state.status = .Running) (loaded : ImageLoaded base state.mem)
    (pc : state.pc = base + BitVec.ofNat 64 (4 * index)) (quiet : metadataSite index = false) :
    MetadataRun base 1 (instructionAccess state instruction) [] state
      ((program base).evalInst instruction state) := by
  have replay := MetadataRun.single inside decodedAt running loaded pc
  rwa [silent_instruction inside decodedAt quiet] at replay

end Snappy.UncompressBlock.ARM64

import SnappyModels.UncompressBlockX86

namespace Snappy.UncompressBlock.X86_64

open X86

inductive AccessKind where
  | fetch | read | write
  deriving DecidableEq, Repr

structure Access where
  kind : AccessKind
  address : Val
  width : Nat
  deriving DecidableEq, Repr

def Site.accesses (site : Site) (state : Cpu) : List Access :=
  let next := state.rip + BitVec.ofNat 64 site.instruction.len
  ⟨.fetch, state.rip, site.bytes.length⟩ ::
    match site.instruction.op with
    | .mov size (.mem address) _ => [⟨.write, address.addr state next, size.bytes⟩]
    | .mov size _ (.mem address) => [⟨.read, address.addr state next, size.bytes⟩]
    | .movx _ _ size _ (.mem address) => [⟨.read, address.addr state next, size.bytes⟩]
    | .ret => [⟨.read, state.regs.rsp, 8⟩]
    | _ => []

private def scratch : GPR → Bool
  | .rax | .rcx | .rdx | .rsi | .rdi | .r8 | .r9 | .r10 | .r11 => true
  | _ => false

private def direct : Operand → Bool
  | .reg _ | .imm _ => true
  | _ => false

def admitted (instruction : Instr) : Bool :=
  match instruction.op with
  | .mov _ (.reg dest) _ | .movx _ _ _ dest _ | .lea _ dest _ => scratch dest
  | .mov _ (.mem _) source => direct source
  | .bin _ _ (.reg dest) source => scratch dest && direct source
  | .un _ _ (.reg dest) | .shift _ _ (.reg dest) _ => scratch dest
  | .jcc _ _ | .jmp (.rel _) | .ret => true
  | _ => false

theorem image_admitted : sites.all (fun site => admitted site.instruction) = true := by
  decide +kernel

private theorem check_site_bounds : sites.all (fun site => site.offset + site.bytes.length ≤ 385) = true := by
  decide +kernel

private theorem check_site_lengths : sites.all (fun site => site.instruction.len == site.bytes.length) = true := by
  decide +kernel

theorem site_within {site : Site} (member : site ∈ sites) :
    site.offset + site.bytes.length ≤ 385 := by
  have checked := List.all_eq_true.mp check_site_bounds site member
  exact of_decide_eq_true checked

theorem site_length {site : Site} (member : site ∈ sites) : site.instruction.len = site.bytes.length :=
  beq_iff_eq.mp (List.all_eq_true.mp check_site_lengths site member)

structure Retired (base : Val) (event : List Access) (before after : Cpu) : Prop where
  actual : ∃ site, fetch base before = some site ∧ step site.instruction before = after ∧
    event = site.accesses before
  running : before.ms = none
  live : after.ms = none

inductive Traced (base : Val) : List (List Access) → Cpu → Cpu → Prop where
  | done (state : Cpu) : Traced base [] state state
  | next {event trace before middle final} :
    Retired base event before middle → Traced base trace middle final →
    Traced base (event :: trace) before final

theorem Traced.append {base : Val} {before middle final : Cpu} {first rest : List (List Access)}
    (left : Traced base first before middle) (right : Traced base rest middle final) :
    Traced base (first ++ rest) before final := by
  induction left with
  | done => exact right
  | next step _ ih => exact .next step (ih right)

theorem Retired.single {base : Val} {before : Cpu} {site : Site}
    (location : siteAt site.offset = some site)
    (image : ImageLoaded base before.mem) (pc : before.rip = base + BitVec.ofNat 64 site.offset)
    (running : before.ms = none) (live : (step site.instruction before).ms = none) :
    Traced base [site.accesses before] before (step site.instruction before) := by
  have member := List.mem_of_find?_eq_some location
  have included := site_within member
  have fetched := fetched_at location image pc (by omega)
  exact .next ⟨⟨site, fetched, rfl, rfl⟩, running, live⟩ (.done _)

theorem Retired.selected {base : Val} {event : List Access} {before after : Cpu}
    (retired : Retired base event before after) :
    ∃ site ∈ sites, before.rip = base + BitVec.ofNat 64 site.offset ∧
      event = site.accesses before ∧ after = step site.instruction before := by
  obtain ⟨site, fetched, ran, accesses⟩ := retired.actual
  let offset := (before.rip - base).toNat
  unfold fetch at fetched
  change ((siteAt offset).bind fun selected =>
    (guard (Site.bytesAt before.mem before.rip selected.bytes.length == selected.bytes) : Option Unit).bind fun _ =>
      some selected) = some site at fetched
  cases located : siteAt offset with
  | none =>
    rw [located] at fetched
    cases fetched
  | some selected =>
    have same : selected = site := by
      rw [located] at fetched
      simp [guard] at fetched
      split at fetched
      · exact Option.some.inj fetched
      · contradiction
    subst selected
    have member := List.mem_of_find?_eq_some located
    have exactOffset : site.offset = offset := by
      have matching := List.find?_some located
      exact beq_iff_eq.mp matching
    refine ⟨site, member, ?_, accesses, ran.symm⟩
    rw [exactOffset]
    change before.rip = base + BitVec.ofNat 64 (before.rip - base).toNat
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm base, BitVec.sub_add_cancel]

/-- Every retired instruction fetches only the decoded bytes of its site.
The return does not fetch bytes from the continuation. -/
theorem Traced.fetchWithin {base : Val} {start final : Cpu} {trace : List (List Access)}
    (execution : Traced base trace start final) :
    ∀ event ∈ trace, ∀ access ∈ event, access.kind = .fetch →
      ∃ offset, access.address = base + BitVec.ofNat 64 offset ∧
        offset + access.width ≤ 385 := by
  induction execution with
  | done =>
    simp
  | @next event rest before middle final retired execution ih =>
    intro group listed access member instruction
    simp only [List.mem_cons] at listed
    rcases listed with rfl | later
    · obtain ⟨site, inImage, location, actual, _⟩ := retired.selected
      have fetched :
          access = ⟨.fetch, before.rip, site.bytes.length⟩ := by
        rw [actual] at member
        unfold Site.accesses at member
        simp only [List.mem_cons] at member
        rcases member with fetched | data
        · exact fetched
        · split at data <;> simp_all
      rw [fetched]
      exact ⟨site.offset, location, site_within inImage⟩
    · exact ih group later access member instruction


end Snappy.UncompressBlock.X86_64

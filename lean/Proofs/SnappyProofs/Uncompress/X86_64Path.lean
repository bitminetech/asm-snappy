import SnappyProofs.Uncompress.X86_64Image
import SnappyProofs.UncompressBlock.X86_64Live

namespace Snappy.Uncompress.X86_64

open X86
open Snappy.ReadLength.X86_64 (Access Region Site)
open Snappy.ReadLength.X86_64 (containsOffset distinctAddresses)

private theorem sitePC {α : Type} (offset : α → Nat) {cpu : Cpu} {base : Val} {sites : List α} {found : α}
    (located : sites.find? (fun loc => offset loc == (cpu.rip - base).toNat) = some found) :
    cpu.rip = base + BitVec.ofNat 64 (offset found) := by
  have selected : (offset found == (cpu.rip - base).toNat) = true :=
    List.find?_some (p := fun loc => offset loc == (cpu.rip - base).toNat) located
  rw [beq_iff_eq.mp selected, BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]

private theorem wrapperWithin {base : Val} {cpu : Cpu} {site : Site}
    (valid : (⟨base, 143⟩ : Region).valid) (fetched : fetch base cpu = some site) :
    (⟨base, 143⟩ : Region).contains cpu.rip 1 := by
  unfold fetch at fetched
  cases found : siteAt (cpu.rip - base).toNat with
  | none => rw [found] at fetched; cases fetched
  | some observed =>
    have inside := siteFits observed (List.mem_of_find?_eq_some found)
    rw [sitePC Site.offset found]
    exact containsOffset valid (by change observed.offset + 1 ≤ 143; omega) (by decide)

set_option maxHeartbeats 3000000 in
private theorem decoderWithin {base : Val} {cpu : Cpu} {site : Snappy.UncompressBlock.X86_64.Site}
    (valid : (⟨base, 385⟩ : Region).valid)
    (fetched : Snappy.UncompressBlock.X86_64.fetch base cpu = some site) :
    (⟨base, 385⟩ : Region).contains cpu.rip 1 := by
  unfold Snappy.UncompressBlock.X86_64.fetch at fetched
  cases found : Snappy.UncompressBlock.X86_64.siteAt (cpu.rip - base).toNat with
  | none => rw [found] at fetched; cases fetched
  | some observed =>
    have member := List.mem_of_find?_eq_some found
    have inside := Snappy.UncompressBlock.X86_64.site_within member
    have decodes : ∀ candidate ∈ Snappy.UncompressBlock.X86_64.sites, 0 < candidate.bytes.length := by
      decide +kernel
    have positive := decodes observed member
    rw [sitePC Snappy.UncompressBlock.X86_64.Site.offset found]
    exact containsOffset valid (by change observed.offset + 1 ≤ 385; omega) (by decide)

private def decoderAccess (access : Snappy.UncompressBlock.X86_64.Access) : Access :=
  ⟨match access.kind with
    | .fetch => .fetch
    | .read => .read
    | .write => .write, access.address, access.width⟩

def decoderEvents (trace : List (List Snappy.UncompressBlock.X86_64.Access)) : List (List Access) :=
  trace.map (List.map decoderAccess)

def linkedFetch (base : Val) (cpu : Cpu) : Option (Instr × List Access) :=
  match fetch base cpu with
  | some site => some (site.instruction, wrapperAccesses site cpu)
  | none =>
    match Snappy.ReadLength.X86_64.fetch (readerBase base) cpu with
    | some site => some (site.instruction, site.accesses cpu)
    | none => (Snappy.UncompressBlock.X86_64.fetch (decoderBase base) cpu).map fun site =>
      (site.instruction, (site.accesses cpu).map decoderAccess)

structure Retires (base : Val) (event : List Access) (before after : Cpu) : Prop where
  execution : ∃ instruction, linkedFetch base before = some (instruction, event) ∧ step instruction before = after
  running : before.ms = none
  remainsRunning : after.ms = none

inductive Path (base : Val) : List (List Access) → Cpu → Cpu → Prop where
  | done (cpu : Cpu) : Path base [] cpu cpu
  | step : Retires base event before after → Path base tail after final → Path base (event :: tail) before final

theorem Path.append {base : Val} {a b : List (List Access)} {start middle final : Cpu}
    (head : Path base a start middle) (tail : Path base b middle final) : Path base (a ++ b) start final := by
  induction head with
  | done => exact tail
  | step retired _ ih => exact .step retired (ih tail)

theorem Path.unique {base : Val} {start left right : Cpu} {a b : List (List Access)}
    (first : Path base a start left) (second : Path base b start right)
    (stopLeft : linkedFetch base left = none) (stopRight : linkedFetch base right = none) :
    left = right ∧ a = b := by
  induction first generalizing right b with
  | done =>
    cases second with
    | done => exact ⟨rfl, rfl⟩
    | step next _ =>
      obtain ⟨_, fetched, _⟩ := next.execution
      rw [stopLeft] at fetched
      cases fetched
  | @step event start middle tail left head _ ih =>
    obtain ⟨_, fetched, outcome⟩ := head.execution
    cases second with
    | done => rw [stopRight] at fetched; cases fetched
    | @step otherEvent _ otherMiddle otherTail _ next remaining =>
      obtain ⟨_, otherFetched, otherOutcome⟩ := next.execution
      rw [fetched] at otherFetched
      cases otherFetched
      have nextPath : Path base otherTail middle right := (otherOutcome.symm.trans outcome) ▸ remaining
      obtain ⟨same, trace⟩ := ih nextPath stopLeft stopRight
      exact ⟨same, congrArg (List.cons _) trace⟩

def decodedSite (offset : Nat) : Site := (siteAt offset).getD ⟨0, [], ⟨.ret, 1⟩⟩

def CheckedSite (offset : Nat) (instruction : Instr) : Prop :=
  let site := decodedSite offset
  siteAt offset = some site ∧ site.offset = offset ∧ site.instruction = instruction ∧
    site.bytes.length = instruction.len

instance (offset : Nat) (instruction : Instr) : Decidable (CheckedSite offset instruction) :=
  inferInstanceAs (Decidable (siteAt offset = some (decodedSite offset) ∧ (decodedSite offset).offset = offset ∧
    (decodedSite offset).instruction = instruction ∧ (decodedSite offset).bytes.length = instruction.len))

theorem retireAt {base : Val} {before after : Cpu} {offset : Nat} {instruction : Instr}
    (checked : CheckedSite offset instruction) (image : ImageLoaded base before.mem)
    (pc : before.rip = base + BitVec.ofNat 64 offset) (live : before.ms = none) (running : after.ms = none)
    (execution : step instruction before = after) :
    Retires base (observes instruction instruction.len before) before after := by
  let site := decodedSite offset
  obtain ⟨present, offsetEq, decoded, width⟩ := checked
  change site.instruction = instruction at decoded
  change site.bytes.length = instruction.len at width
  have location : siteAt site.offset = some site := by rwa [offsetEq]
  have fits := (siteFits site (List.mem_of_find?_eq_some location)).1
  have fetched : fetch base before = some site :=
    fetched_at location image (by rwa [offsetEq]) (by omega)
  refine ⟨⟨instruction, ?_, execution⟩, live, running⟩
  simp only [linkedFetch, fetched, wrapperAccesses, decoded, width]

structure Layout (base : Val) : Prop where
  wrapperValid : (⟨base, 143⟩ : Region).valid
  readerValid : (⟨readerBase base, 79⟩ : Region).valid
  decoderValid : (⟨decoderBase base, 385⟩ : Region).valid
  wrapperReader : (⟨base, 143⟩ : Region).disjoint ⟨readerBase base, 79⟩
  wrapperDecoder : (⟨base, 143⟩ : Region).disjoint ⟨decoderBase base, 385⟩
  readerDecoder : (⟨readerBase base, 79⟩ : Region).disjoint ⟨decoderBase base, 385⟩

theorem linkedFetch_outside {base : Val} {cpu : Cpu} (layout : Layout base)
    (wrapper : ¬ (⟨base, 143⟩ : Region).contains cpu.rip 1)
    (reader : ¬ (⟨readerBase base, 79⟩ : Region).contains cpu.rip 1)
    (decoder : ¬ (⟨decoderBase base, 385⟩ : Region).contains cpu.rip 1) :
    linkedFetch base cpu = none := by
  cases f : fetch base cpu with
  | some site => exact False.elim (wrapper (wrapperWithin layout.wrapperValid f))
  | none =>
    cases r : Snappy.ReadLength.X86_64.fetch (readerBase base) cpu with
    | some site => exact False.elim (reader (Snappy.GetUncompressedLength.X86_64.readerFetchedWithin layout.readerValid r))
    | none =>
      cases d : Snappy.UncompressBlock.X86_64.fetch (decoderBase base) cpu with
      | some site => exact False.elim (decoder (decoderWithin layout.decoderValid d))
      | none => simp [linkedFetch, f, r, d]

theorem link_reader {base : Val} {start final : Cpu} {trace : List (List Access)}
    (layout : Layout base)
    (execution : Snappy.ReadLength.X86_64.Path (readerBase base) trace start final) :
    Path base trace start final := by
  induction execution with
  | refl => exact .done _
  | @step event trace before middle final retired _ ih =>
    obtain ⟨site, fetched, next, rfl, live, noFault⟩ := retired.executed
    have within := Snappy.GetUncompressedLength.X86_64.readerFetchedWithin layout.readerValid fetched
    have outside : fetch base before = none := by
      cases probe : fetch base before with
      | none => rfl
      | some candidate =>
        exact False.elim (distinctAddresses layout.wrapperReader (wrapperWithin layout.wrapperValid probe) within)
    exact .step ⟨⟨site.instruction, by simp [linkedFetch, outside, fetched], next⟩, live, noFault⟩ ih

theorem link_decoder {base : Val} {start final : Cpu} {trace : List (List Snappy.UncompressBlock.X86_64.Access)}
    (layout : Layout base)
    (execution : Snappy.UncompressBlock.X86_64.Traced (decoderBase base) trace start final) :
    Path base (decoderEvents trace) start final := by
  induction execution with
  | done => exact .done _
  | @next event rest before middle final retired _ ih =>
    obtain ⟨site, fetched, next, rfl⟩ := retired.actual
    have within := decoderWithin layout.decoderValid fetched
    have wrapper : fetch base before = none := by
      cases probe : fetch base before with
      | none => rfl
      | some candidate =>
        exact False.elim (distinctAddresses layout.wrapperDecoder (wrapperWithin layout.wrapperValid probe) within)
    have reader : Snappy.ReadLength.X86_64.fetch (readerBase base) before = none := by
      cases probe : Snappy.ReadLength.X86_64.fetch (readerBase base) before with
      | none => rfl
      | some candidate => exact False.elim (distinctAddresses layout.readerDecoder
          (Snappy.GetUncompressedLength.X86_64.readerFetchedWithin layout.readerValid probe) within)
    exact .step ⟨⟨site.instruction, by simp [linkedFetch, wrapper, reader, fetched], next⟩,
      retired.running, retired.live⟩ ih

end Snappy.Uncompress.X86_64

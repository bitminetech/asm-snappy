import SnappyModels.GetUncompressedLength
import SnappyProofs.ReadLength.X86_64Footprint

namespace Snappy.GetUncompressedLength.X86_64

open X86
open Snappy.ReadLength.X86_64 (Access Site Region)

private def mem (base : GPR) (offset : Val) : Operand := .mem {base := some base, disp := offset}

private def decode (bytes : List UInt8) : Option Instr :=
  let make (op : Op) := some ⟨op, bytes.length⟩
  match bytes with
  | [0x53] => make (.push .q (.reg .rbx))
  | [0x5b] => make (.pop .q (.reg .rbx))
  | [0x48, 0x83, 0xec, offset] =>
    make (.bin .sub .q (.reg .rsp) (.imm (offset.toBitVec.signExtend 64)))
  | [0x48, 0x01, 0xf8] => make (.bin .add .q (.reg .rax) (.reg .rdi))
  | [0x48, 0x89, 0x04, 0x24] => make (.mov .q (mem .rsp 0) (.reg .rax))
  | [0x48, 0x89, 0x44, 0x24, offset] =>
    make (.mov .q (mem .rsp (offset.toBitVec.signExtend 64)) (.reg .rax))
  | [0x48, 0x8b, 0x4c, 0x24, offset] =>
    make (.mov .q (.reg .rcx) (mem .rsp (offset.toBitVec.signExtend 64)))
  | [0x48, 0x8d, 0x74, 0x24, offset] =>
    make (.lea .q .rsi {base := some .rsp, disp := offset.toBitVec.signExtend 64})
  | [0x48, 0x85, 0xc0] => make (.bin .test .q (.reg .rax) (.reg .rax))
  | [0xe8, a, b, c, d] => make (.call (.rel ((d.toBitVec ++ c.toBitVec ++ b.toBitVec ++ a.toBitVec).signExtend 64)))
  | _ => Snappy.ReadLength.X86_64.decode bytes

def sites : List Site :=
  (Image.x86_64Instructions.foldl (fun (offset, former) bytes =>
    (offset + bytes.length, match decode bytes with
    | some instruction => ⟨offset, bytes, instruction⟩ :: former
    | none => former)) (0, [])).2.reverse

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem sites_image : sites.map Site.bytes = Image.x86_64Instructions := by decide +kernel

def siteAt (offset : Nat) : Option Site := sites.find? fun site => site.offset == offset

def WrapperImage (base : Val) (memory : Mem) : Prop :=
  ∀ site ∈ sites, Site.bytesAt memory (base + BitVec.ofNat 64 site.offset) site.bytes.length = site.bytes

def fetch (base : Val) (s : Cpu) : Option Site := do
  let site ← siteAt (s.rip - base).toNat
  guard (Site.bytesAt s.mem s.rip site.bytes.length == site.bytes)
  pure site

theorem fetched_at {site : Site} {base : Val} {s : Cpu}
    (located : siteAt site.offset = some site) (image : WrapperImage base s.mem)
    (pc : s.rip = base + BitVec.ofNat 64 site.offset) (within : site.offset < 2 ^ 64) :
    fetch base s = some site := by
  have member := List.mem_of_find?_eq_some located
  have bytes : Site.bytesAt s.mem s.rip site.bytes.length = site.bytes := pc.symm ▸ image site member
  have relative : (s.rip - base).toNat = site.offset := by
    rw [pc, BitVec.add_comm base, BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt within]
  simp [fetch, relative, located, bytes, guard]

def observes (instruction : Instr) (width : Nat) (s : Cpu) : List Access :=
  Snappy.ReadLength.X86_64.instrAccesses instruction width s ++ match instruction.op with
  | .push .. | .call .. => [⟨.write, s.regs.rsp - 8#64, 8⟩]
  | .pop .. => [⟨.read, s.regs.rsp, 8⟩]
  | _ => []

def wrapperAccesses (site : Site) (s : Cpu) : List Access := observes site.instruction site.bytes.length s

theorem siteFits : ∀ site ∈ sites, site.offset + site.bytes.length ≤ 60 ∧ 0 < site.bytes.length := by
  decide +kernel

private theorem readerSiteFits : ∀ site ∈ Snappy.ReadLength.X86_64.sites, site.offset < 79 := by
  decide +kernel

private theorem matchedPC {s : Cpu} {base : Val} {site : Site} {table : List Site}
    (found : table.find? (fun loc => loc.offset == (s.rip - base).toNat) = some site) :
    s.rip = base + BitVec.ofNat 64 site.offset := by
  have selected : (site.offset == (s.rip - base).toNat) = true :=
    List.find?_some (p := fun (loc : Site) => loc.offset == (s.rip - base).toNat) found
  have offset := beq_iff_eq.mp selected
  rw [offset, BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]

theorem wrapperFetchedWithin {base : Val} {s : Cpu} {site : Site}
    (valid : (⟨base, 60⟩ : Region).valid) (fetched : fetch base s = some site) :
    (⟨base, 60⟩ : Region).contains s.rip 1 := by
  unfold fetch at fetched
  cases found : siteAt (s.rip - base).toNat with
  | none => rw [found] at fetched; cases fetched
  | some observed =>
    have inside := siteFits observed (List.mem_of_find?_eq_some found)
    rw [matchedPC found]
    exact Snappy.ReadLength.X86_64.containsOffset valid (by change observed.offset + 1 ≤ 60; omega) (by decide)

theorem readerFetchedWithin {base : Val} {s : Cpu} {site : Site}
    (valid : (⟨base, 79⟩ : Region).valid) (fetched : Snappy.ReadLength.X86_64.fetch base s = some site) :
    (⟨base, 79⟩ : Region).contains s.rip 1 := by
  unfold Snappy.ReadLength.X86_64.fetch at fetched
  cases found : Snappy.ReadLength.X86_64.siteAt (s.rip - base).toNat with
  | none => rw [found] at fetched; cases fetched
  | some observed =>
    have inside := readerSiteFits observed (List.mem_of_find?_eq_some found)
    rw [matchedPC found]
    exact Snappy.ReadLength.X86_64.containsOffset valid inside (by decide)

def linkedFetch (outer reader : Val) (s : Cpu) : Option (Instr × List Access) :=
  match fetch outer s with
  | some site => some (site.instruction, wrapperAccesses site s)
  | none => (Snappy.ReadLength.X86_64.fetch reader s).map fun site => (site.instruction, site.accesses s)

structure Retires (outer reader : Val) (event : List Access) (s t : Cpu) : Prop where
  instruction : ∃ decoded, linkedFetch outer reader s = some (decoded, event) ∧ step decoded s = t
  live : s.ms = none
  remainsLive : t.ms = none

def decodedSite (offset : Nat) : Site := (siteAt offset).getD ⟨0, [], ⟨.ret, 1⟩⟩

def CheckedSite (offset : Nat) (instruction : Instr) : Prop :=
  let site := decodedSite offset
  siteAt offset = some site ∧ site.offset = offset ∧ site.instruction = instruction ∧
    site.bytes.length = instruction.len

instance (offset : Nat) (instruction : Instr) : Decidable (CheckedSite offset instruction) :=
  inferInstanceAs (Decidable (siteAt offset = some (decodedSite offset) ∧ (decodedSite offset).offset = offset ∧
    (decodedSite offset).instruction = instruction ∧ (decodedSite offset).bytes.length = instruction.len))

theorem retireAt {outer reader : Val} {s t : Cpu} {offset : Nat} {instruction : Instr}
    (checked : CheckedSite offset instruction) (image : WrapperImage outer s.mem)
    (pc : s.rip = outer + BitVec.ofNat 64 offset) (live : s.ms = none) (after : t.ms = none)
    (exec : step instruction s = t) : Retires outer reader (observes instruction instruction.len s) s t := by
  let found := decodedSite offset
  obtain ⟨present, offsetEq, instr, width⟩ := checked
  change found.instruction = instruction at instr
  change found.bytes.length = instruction.len at width
  have located : siteAt found.offset = some found := by rwa [offsetEq]
  have fits := (siteFits found (List.mem_of_find?_eq_some located)).1
  have fetched : fetch outer s = some found := fetched_at located image (by rwa [offsetEq]) (by omega)
  refine ⟨⟨instruction, ?_, exec⟩, live, after⟩
  simp only [linkedFetch, fetched, wrapperAccesses, instr, width]

inductive Path (outer reader : Val) : List (List Access) → Cpu → Cpu → Prop where
  | done (s) : Path outer reader [] s s
  | step : Retires outer reader event s t → Path outer reader tail t u → Path outer reader (event :: tail) s u

theorem Path.append {outer reader : Val} {a b : List (List Access)} {s t u : Cpu}
    (head : Path outer reader a s t) (tail : Path outer reader b t u) : Path outer reader (a ++ b) s u := by
  induction head with
  | done => exact tail
  | step retired _ ih => exact .step retired (ih tail)

theorem Path.unique {outer reader : Val} {s t u : Cpu} {a b : List (List Access)}
    (left : Path outer reader a s t) (right : Path outer reader b s u)
    (stopLeft : linkedFetch outer reader t = none) (stopRight : linkedFetch outer reader u = none) :
    t = u ∧ a = b := by
  induction left generalizing u b with
  | done =>
    cases right with
    | done => exact ⟨rfl, rfl⟩
    | step head _ => obtain ⟨_, fetched, _⟩ := head.instruction; rw [stopLeft] at fetched; cases fetched
  | @step event initial middle tail final head _ ih =>
    obtain ⟨_, decoded, state⟩ := head.instruction
    cases right with
    | done => rw [stopRight] at decoded; cases decoded
    | @step otherEvent _ otherMiddle otherTail _ other remaining =>
      obtain ⟨_, decodedOther, stateOther⟩ := other.instruction
      rw [decoded] at decodedOther
      cases decodedOther
      have next : Path outer reader otherTail middle u := (stateOther.symm.trans state) ▸ remaining
      obtain ⟨same, trace⟩ := ih next stopLeft stopRight
      exact ⟨same, congrArg (List.cons _) trace⟩

theorem linkedFetch_outside {outer reader : Val} {s : Cpu}
    (outerValid : (⟨outer, 60⟩ : Region).valid) (readerValid : (⟨reader, 79⟩ : Region).valid)
    (outsideWrapper : ¬ (⟨outer, 60⟩ : Region).contains s.rip 1)
    (outsideReader : ¬ (⟨reader, 79⟩ : Region).contains s.rip 1) : linkedFetch outer reader s = none := by
  cases wrapper : fetch outer s with
  | some site => exact False.elim (outsideWrapper (wrapperFetchedWithin outerValid wrapper))
  | none =>
    cases callee : Snappy.ReadLength.X86_64.fetch reader s with
    | some site => exact False.elim (outsideReader (readerFetchedWithin readerValid callee))
    | none => simp [linkedFetch, wrapper, callee]

theorem linkReaderPath {outer reader : Val} {s t : Cpu} {trace : List (List Access)}
    (outerValid : (⟨outer, 60⟩ : Region).valid) (readerValid : (⟨reader, 79⟩ : Region).valid)
    (disjoint : (⟨outer, 60⟩ : Region).disjoint ⟨reader, 79⟩)
    (path : Snappy.ReadLength.X86_64.Path reader trace s t) : Path outer reader trace s t := by
  induction path with
  | refl => exact .done _
  | @step event trace initial middle final head _ ih =>
    obtain ⟨site, loaded, outcome, rfl, live, noFault⟩ := head.executed
    have outside : fetch outer initial = none := by
      cases fetched : fetch outer initial with
      | none => rfl
      | some candidate =>
        exact False.elim (Snappy.ReadLength.X86_64.distinctAddresses disjoint
          (wrapperFetchedWithin outerValid fetched) (readerFetchedWithin readerValid loaded))
    exact .step ⟨⟨site.instruction, by simp [linkedFetch, outside, loaded], outcome⟩, live, noFault⟩ ih

end Snappy.GetUncompressedLength.X86_64

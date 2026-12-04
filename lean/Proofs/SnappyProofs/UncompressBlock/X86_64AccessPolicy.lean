import SnappyProofs.UncompressBlock.X86_64AccessSites
import SnappyProofs.UncompressBlock.X86_64Entry

namespace Snappy.UncompressBlock.X86_64

open X86

def Access.writeAddresses (access : Access) : List Val :=
  if access.kind = .write then (List.range access.width).map (fun index => access.address + BitVec.ofNat 64 index)
  else []

def writeAddresses (event : List Access) : List Val := event.flatMap Access.writeAddresses

def allWrites (trace : List (List Access)) : List Val := trace.flatMap writeAddresses

def PublicRead (initial : Cpu) (address : Val) : Prop :=
  SourceHeaderByte initial address ∨ OutputHeaderByte initial address ∨
    SourceByte initial address ∨ StackByte initial address

def eventSite (initial : Cpu) (event : List Access) : DataSite :=
  match event with
  | first :: _ => dataSite (first.address - initial.rip).toNat
  | [] => .none

theorem exact_trace_offset {base pointer : Val} {offset : Nat} (fits : offset < 385)
    (position : pointer = base + BitVec.ofNat 64 offset) :
    (pointer - base).toNat = offset := by
  rw [position, BitVec.add_comm base, BitVec.add_sub_cancel, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega)]

theorem event_site_at {initial current : Cpu} {offset fetchWidth : Nat} {data : List Access}
    (inside : offset < 385) (pc : current.rip = initial.rip + BitVec.ofNat 64 offset) :
    eventSite initial (⟨.fetch, current.rip, fetchWidth⟩ :: data) = dataSite offset := by
  simp [eventSite, exact_trace_offset inside pc]

def EntryRead (initial : Cpu) (site : DataSite) (address : Val) : Prop :=
  match site with
  | .sourceHeader _ => SourceHeaderByte initial address
  | .outputHeader _ => OutputHeaderByte initial address
  | .metadata _ | .literalPayload _ => SourceByte initial address
  | .returnWord => StackByte initial address
  | _ => False

theorem EntryRead.public {initial : Cpu} {site : DataSite} {address : Val}
    (read : EntryRead initial site address) : PublicRead initial address := by
  cases site
  case sourceHeader => exact Or.inl read
  case outputHeader => exact Or.inr (Or.inl read)
  case metadata | literalPayload => exact Or.inr (Or.inr (Or.inl read))
  case returnWord => exact Or.inr (Or.inr (Or.inr read))
  all_goals contradiction

def PayloadSite (site : DataSite) : Prop :=
  (∃ width, site = .literalPayload width) ∨ ∃ width, site = .copyPayload width

/-- Memory reads come from borrowed inputs or from bytes initialized earlier
in the same execution. The prior list is the exact chronological write log. -/
def ReadAllowed (initial : Cpu) (prior : List Val) (event : List Access) (access : Access) : Prop :=
  access.kind = .read → ∀ lane < access.width,
    EntryRead initial (eventSite initial event) (access.address + BitVec.ofNat 64 lane) ∨
      (PayloadSite (eventSite initial event) ∧ access.address + BitVec.ofNat 64 lane ∈ prior)

inductive ScopedReads (initial : Cpu) : List Val → List (List Access) → Prop where
  | done (prior : List Val) : ScopedReads initial prior []
  | next {prior event rest} :
      (∀ access ∈ event, ReadAllowed initial prior event access) →
      ScopedReads initial (prior ++ writeAddresses event) rest →
      ScopedReads initial prior (event :: rest)

theorem ScopedReads.append {initial : Cpu} {prior : List Val} {first rest : List (List Access)}
    (left : ScopedReads initial prior first) (right : ScopedReads initial (prior ++ allWrites first) rest) :
    ScopedReads initial prior (first ++ rest) := by
  induction left with
  | done => simpa [allWrites] using right
  | @next prior event tail allowed priorReads ih =>
    refine .next allowed (ih ?_)
    simpa only [allWrites, List.flatMap_cons, List.append_assoc] using right

theorem ScopedReads.mono {initial : Cpu} {prior larger : List Val} {trace : List (List Access)}
    (scope : ScopedReads initial prior trace) (includes : ∀ address ∈ prior, address ∈ larger) :
    ScopedReads initial larger trace := by
  induction scope generalizing larger with
  | done => exact .done _
  | @next prior event tail allowed priorReads ih =>
    refine .next ?_ (ih ?_)
    · intro access observed isRead lane inside
      exact (allowed access observed isRead lane inside).imp_right (fun old => ⟨old.1, includes _ old.2⟩)
    · intro address included
      rcases List.mem_append.mp included with earlier | now
      · exact List.mem_append_left _ (includes _ earlier)
      · exact List.mem_append_right _ now

theorem readOnlyGroup {initial : Cpu} {prior : List Val} {event : List Access}
    (noRead : ∀ access ∈ event, access.kind ≠ .read) :
    ScopedReads initial prior [event] :=
  .next (fun access present kind => False.elim (noRead access present kind)) (.done _)

theorem externalReadGroup {initial : Cpu} {prior : List Val} {address pc : Val} {width fetchWidth : Nat}
    (owned : ∀ lane < width, EntryRead initial
      (eventSite initial [⟨.fetch, pc, fetchWidth⟩, ⟨.read, address, width⟩])
      (address + BitVec.ofNat 64 lane)) :
    ScopedReads initial prior [[⟨.fetch, pc, fetchWidth⟩, ⟨.read, address, width⟩]] := by
  refine .next ?_ (.done _)
  intro access present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl
  · intro impossible
    contradiction
  · exact fun _ lane inside => .inl (owned lane inside)

def ReadFree (trace : List (List Access)) : Prop :=
  ∀ event ∈ trace, ∀ access ∈ event, access.kind ≠ .read

theorem ReadFree.nil : ReadFree [] := by simp [ReadFree]

theorem ReadFree.append {first rest : List (List Access)} (left : ReadFree first) (right : ReadFree rest) :
    ReadFree (first ++ rest) := by
  intro event listed
  rcases List.mem_append.mp listed with a | b
  · exact left event a
  · exact right event b

theorem ReadFree.scopedReads {initial : Cpu} {trace : List (List Access)} (free : ReadFree trace)
    (prior : List Val) : ScopedReads initial prior trace := by
  induction trace generalizing prior with
  | nil => exact .done _
  | cons event rest ih =>
    refine .next ?_ (ih ?_ _)
    · intro access present read
      exact False.elim (free event (.head _) access present read)
    · intro next belongs
      exact free next (.tail _ belongs)

theorem NoData.readFree (before : Cpu) (address : Val) (width : Nat) (site : DataSite)
    (noRead : match site with | .none | .output _ => True | _ => False) :
    ReadFree [⟨.fetch, address, width⟩ :: site.accesses before] := by
  cases site <;> first | contradiction | simp [ReadFree, DataSite.accesses]


theorem ScopedReads.append_any {initial : Cpu} {left right : List (List Access)}
    (a : ∀ prior, ScopedReads initial prior left) (b : ∀ prior, ScopedReads initial prior right) :
    ∀ prior, ScopedReads initial prior (left ++ right) :=
  fun prior => (a prior).append (b _)

theorem ScopedReads.after_readfree {initial : Cpu} {left right : List (List Access)}
    (free : ReadFree left) (next : ∀ prior, ScopedReads initial prior right) :
    ∀ prior, ScopedReads initial prior (left ++ right) :=
  ScopedReads.append_any free.scopedReads next


end Snappy.UncompressBlock.X86_64

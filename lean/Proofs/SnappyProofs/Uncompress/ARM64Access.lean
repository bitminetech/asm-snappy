import SnappyProofs.Uncompress.ARM64Expected
import SnappyProofs.UncompressBlock.ARM64OwnedTrace

namespace Snappy.Uncompress.ARM64

open Arm64
open Snappy.ReadLength.ARM64 (Region)
open Snappy.UncompressBlock.ARM64 (InputByte OwnedTrace GrantedAfter)

inductive OwnedSequence (s : Invocation) : List Access → List Access → Prop where
  | done (prior : List Access) : OwnedSequence s prior []
  | next {prior : List Access} {a : Access} {rest : List Access}
      (granted : Owned s prior a) (thenRows : OwnedSequence s (prior ++ [a]) rest) :
      OwnedSequence s prior (a :: rest)

theorem OwnedSequence.append {s : Invocation} {prior head tail : List Access}
    (first : OwnedSequence s prior head) (rest : OwnedSequence s (prior ++ head) tail) :
    OwnedSequence s prior (head ++ tail) := by
  induction first with
  | done prior => simpa only [List.append_nil, List.nil_append] using rest
  | @next prior a head allowed _ ih =>
    exact .next allowed (ih (by simpa only [List.append_assoc, List.singleton_append] using rest))

theorem Owned.extend {s : Invocation} {prior added : List Access} {access : Access}
    (granted : Owned s prior access) : Owned s (added ++ prior) access := by
  intro address within
  have result := granted address within
  cases kind : access.kind <;> simp only [kind] at result
  case fetch => exact result
  case write => exact result
  case read =>
    rcases result with input | stack | size | ⟨output, write, mem, op, byte⟩
    · exact .inl input
    · exact .inr (.inl stack)
    · exact .inr (.inr (.inl size))
    · exact .inr (.inr (.inr ⟨output, write, List.mem_append_right added mem, op, byte⟩))

theorem OwnedSequence.extend {s : Invocation} {prior added rows : List Access}
    (owned : OwnedSequence s prior rows) : OwnedSequence s (added ++ prior) rows := by
  induction owned with
  | done prior => exact .done _
  | next permitted _ ih =>
    exact .next permitted.extend (by simpa only [List.append_assoc] using ih)

theorem OwnedSequence.access {s : Invocation} {prior before after : List Access} {a : Access}
    (owned : OwnedSequence s prior (before ++ a :: after)) :
    Owned s (prior ++ before) a := by
  induction before generalizing prior with
  | nil =>
    cases owned with
    | next grant _ => simpa only [List.append_nil] using grant
  | cons b tail ih =>
    cases owned with
    | next _ rest => simpa only [List.append_assoc, List.singleton_append] using ih rest

theorem Owned.foreign_disjoint {s : Invocation} {prior : List Access} {access : Access}
    (entry : Entry s) (owned : Owned s prior access) : ForeignDisjoint s access := by
  intro address appears foreign overlap independent
  have found := owned address appears
  obtain ⟨otherOut, otherSource⟩ := independent address overlap
  cases kind : access.kind <;> simp only [kind] at found
  case fetch =>
    exact ⟨by decide, fun write => otherSource write (.inl found)⟩
  case write =>
    exact (otherOut found).elim
  case read =>
    refine ⟨by decide, ?_⟩
    intro write
    rcases found with input | stack | size | ⟨output, _⟩
    · exact otherSource write (.inr input)
    · exact otherOut (.inl stack)
    · obtain ⟨i, within, same⟩ := size
      apply otherOut
      refine .inr ⟨i, ?_, same⟩
      exact Nat.lt_of_lt_of_le within entry.physicalOutputAtLeastWord
    · exact otherOut (.inr output)

private theorem local_input {s : Invocation} {state : State} {declared used : Nat}
    (entry : Entry s) (layout : DecoderLayout s state declared used) {address : Addr} (input : InputByte state address) :
    ReadOnlyByte s address ∨ ByteIn (frameRegion s) address := by
  rcases input with hdr | hdr | input
  · exact .inr (stack_header layout (.inl hdr))
  · exact .inr (stack_header layout (.inr hdr))
  · exact .inl (.inl (source_inside entry layout input))

private theorem translate_block_grant {s : Invocation} {state : State} {declared used : Nat}
    {prior : List Access} {a : Access} (entry : Entry s) (capacity : 24 + declared ≤ s.capacity)
    (layout : DecoderLayout s state declared used) (pc : state.pc = blockBase s.cpu.pc)
    (grant : GrantedAfter state prior a) : Owned s prior a := by
  intro address within
  have granted := grant address within
  cases kind : a.kind <;> simp only [kind] at granted
  case fetch =>
    obtain ⟨i, hi, addressEq⟩ := granted
    exact .inr (.inr ⟨i, hi, addressEq.trans (congrArg (· + BitVec.ofNat 64 i) pc)⟩)
  case write => exact .inr (output_inside entry capacity layout granted)
  case read =>
    rcases granted with input | ⟨output, written⟩
    · rcases local_input entry layout input with common | stack
      · exact .inl common
      · exact .inr (.inl stack)
    · obtain ⟨write, member, isWrite, lanes⟩ := written
      exact .inr (.inr (.inr ⟨output_inside entry capacity layout output, write, member, isWrite, lanes⟩))

theorem block_owned {s : Invocation} {state : State} {declared used : Nat}
    {before rows : List Access} (entry : Entry s) (capacity : 24 + declared ≤ s.capacity)
    (layout : DecoderLayout s state declared used) (pc : state.pc = blockBase s.cpu.pc)
    (owned : OwnedTrace state before rows) : OwnedSequence s before rows := by
  induction owned with
  | done prior => exact .done prior
  | next grant _ rest => exact .next (translate_block_grant entry capacity layout pc grant) rest

private theorem contains_byte {region : Region} {access : Snappy.ReadLength.ARM64.Access}
    (valid : region.valid) (contained : region.contains access) {i : Nat} (within : i < access.bytes) :
    ByteIn region (access.base + BitVec.ofNat 64 i) := by
  obtain ⟨lo, hi⟩ := contained
  unfold Region.valid at valid
  let offset := access.base.toNat - region.base.toNat + i
  have fit : offset < region.size := by dsimp [offset]; omega
  refine ⟨offset, fit, ?_⟩
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : i < 2 ^ 64), Nat.mod_eq_of_lt (by omega : offset < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : access.base.toNat + i < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : region.base.toNat + offset < 2 ^ 64)]
  dsimp [offset]
  omega

private theorem stack_subbyte {s : Invocation} {addr : Addr} {offset : Nat}
    (inside : offset + 16 ≤ 128)
    (localByte : ByteIn (⟨(frameRegion s).base + BitVec.ofNat 64 offset, 16⟩ : Region) addr) :
    ByteIn (frameRegion s) addr := by
  obtain ⟨i, fit, eq⟩ := localByte
  change i < 16 at fit
  refine ⟨offset + i, by change offset + i < 128; omega, ?_⟩
  rw [eq, BitVec.ofNat_add, BitVec.add_assoc]

private theorem reader_event_owned {s : Invocation} (entry : Entry s)
    {all : List ReaderEvent} {before : List Access}
    (accesses : Snappy.ReadLength.ARM64.accessesWithin (readerPlacement s) all)
    {event : ReaderEvent} (one : event ∈ all) {access : Access} (used : access ∈ readerAccess event) :
    Owned s before access := by
  obtain ⟨exec, read, write⟩ := accesses event one
  unfold readerAccess at used
  rcases List.mem_cons.mp used with fetch | data
  · subst access
    intro address belongs
    obtain ⟨i, fit, rfl⟩ := belongs
    exact .inr (.inl (contains_byte (region := readerRegion s) (access := ⟨event.pc, 4⟩)
      (entry.valid _ (by simp [immutableRegions])) exec fit))
  · rcases List.mem_append.mp data with r | w
    · obtain ⟨io, inReads, eq⟩ := List.mem_map.mp r
      subst access
      intro address belongs
      obtain ⟨i, fit, rfl⟩ := belongs
      rcases read io inReads with span | payload
      · exact .inr (.inl (stack_subbyte (s := s) (offset := 96) (by decide)
          (contains_byte (region := readerSpan s) (slot_valid entry (offset := 96) (by decide)) span fit)))
      · exact .inl (.inl (contains_byte (region := s.input) (entry.valid _ (by simp [immutableRegions]))
          payload fit))
    · obtain ⟨io, inWrites, eq⟩ := List.mem_map.mp w
      subst access
      intro address belongs
      obtain ⟨i, fit, rfl⟩ := belongs
      exact .inl (stack_subbyte (s := s) (offset := 112) (by decide)
        (contains_byte (region := readerResult s) (slot_valid entry (offset := 112) (by decide))
          (write io inWrites) fit))

theorem reader_owned {s : Invocation} {finish : ReaderState} {trace : List ReaderEvent} {before : List Access}
    (entry : Entry s) (footprint : Snappy.ReadLength.ARM64.callFootprint (readerStart s) finish trace) :
    OwnedSequence s before (trace.flatMap readerAccess) := by
  have all (access : Access) (used : access ∈ trace.flatMap readerAccess) (prior : List Access) :
      Owned s prior access := by
    obtain ⟨ev, member, found⟩ := List.mem_flatMap.mp used
    exact reader_event_owned entry footprint.1 member found
  generalize size : trace.flatMap readerAccess = rows at all ⊢
  clear size footprint trace finish
  induction rows generalizing before with
  | nil => exact .done before
  | cons row tail ih =>
    refine .next (all row List.mem_cons_self before) (ih ?_)
    intro a found prior
    exact all a (List.mem_cons_of_mem _ found) prior

end Snappy.Uncompress.ARM64

import SnappyProofs.FrameUncompress.X86_64Ownership
import SnappyProofs.FrameUncompress.X86_64CompressedReaderTrace

namespace Snappy.FrameUncompress.X86_64

open X86
open Snappy.ReadLength.X86_64 (Access Region permitted accessesWithin)
open Snappy.GetUncompressedLength.X86_64 (containsTrans)

theorem compressedFetchOwned {start : Invocation} (entry : Entry start) {past : List (List Access)}
    {offset width : Nat} (fits : offset + width ≤ 567) :
    ∀ op ∈ fetchEvent start.place.code offset width, Owned start.place past op := by
  intro op member
  simp only [fetchEvent, List.mem_singleton] at member
  subst op
  have area : start.place.wrapperCode ∈ start.place.codeRegions := by simp [Placement.codeRegions]
  have code := entry.mapped _ (List.mem_append_left _ (List.mem_append_left _ area))
  change start.place.code.toNat + 567 ≤ 2 ^ 47 at code
  apply ownsFetch entry area
  change start.place.code.toNat ≤ (start.place.code + BitVec.ofNat 64 offset).toNat ∧
    (start.place.code + BitVec.ofNat 64 offset).toNat + width ≤ start.place.code.toNat + 567
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : offset < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : start.place.code.toNat + offset < 2 ^ 64)]
  omega

theorem compressedRowOwned {start : Invocation} (entry : Entry start)
    {past rest : List (List Access)} {data : List Access} {offset width : Nat}
    (fits : offset + width ≤ 567) (operations : ∀ op ∈ data, Owned start.place past op)
    (later : OwnsRows start.place (past ++ [fetchEvent start.place.code offset width ++ data]) rest) :
    OwnsRows start.place past ((fetchEvent start.place.code offset width ++ data) :: rest) := by
  refine .step ?_ later
  intro op member
  rcases List.mem_append.mp member with fetched | read
  · exact compressedFetchOwned entry fits op fetched
  · exact operations op read

theorem compressedStackWrite {start : Invocation} (entry : Entry start)
    {past : List (List Access)} {offset : Nat} (fits : offset + 8 ≤ 112) :
    Owned start.place past ⟨.write, start.place.frameStart + BitVec.ofNat 64 offset, 8⟩ :=
  ownsWrite entry (area := start.place.scratch) (by simp [Placement.mutable]) (localOwned entry fits (by decide))

private theorem readerSetupOwned {start : Invocation} (entry : Entry start)
    (past : List (List Access)) : OwnsRows start.place past (readerSetupEvents start.place) := by
  unfold readerSetupEvents
  refine compressedRowOwned entry (by decide) ?_ (compressedRowOwned entry (by decide) ?_ ?_)
  · intro op member
    simp only [List.mem_singleton] at member
    subst op
    exact compressedStackWrite entry (offset := 8) (by decide)
  · intro op member
    simp only [List.mem_singleton] at member
    subst op
    exact compressedStackWrite entry (offset := 16) (by decide)
  · refine .step (compressedFetchOwned entry (by decide)) (.step (compressedFetchOwned entry (by decide)) ?_)
    refine compressedRowOwned entry (by decide) ?_ .empty
    intro op member
    simp only [List.mem_singleton] at member
    subst op
    rw [← BitVec.add_zero start.place.frameStart]
    exact compressedStackWrite entry (offset := 0) (by decide)

theorem accessByteOfContains {kind : Snappy.ReadLength.X86_64.AccessKind} {base address : Val} {width : Nat}
    (within : (⟨base, width⟩ : Region).contains address 1) :
    AccessByte ⟨kind, base, width⟩ address := by
  obtain ⟨lower, upper⟩ := within
  change base.toNat ≤ address.toNat at lower
  change address.toNat + 1 ≤ base.toNat + width at upper
  let lane := address.toNat - base.toNat
  refine ⟨lane, by change lane < width; omega, ?_⟩
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  have addr := address.isLt
  have noWrap : base.toNat + lane < 2 ^ 64 := by omega
  have small : lane < 2 ^ 64 := by omega
  rw [Nat.mod_eq_of_lt small, Nat.mod_eq_of_lt noWrap]
  omega

theorem readerLocalPrior {start : Invocation} (entry : Entry start) {address : Val}
    (localByte : (localSlot start.place 8 16).contains address 1 ∨
      (⟨start.place.frameStart, 8⟩ : Region).contains address 1) :
    Written (readerSetupEvents start.place) address := by
  let p := start.place
  let row₁ := fetchEvent p.code 299 4 ++ [⟨.write, p.frameStart + 8#64, 8⟩]
  let row₂ := fetchEvent p.code 303 5 ++ [⟨.write, p.frameStart + 16#64, 8⟩]
  let row₃ := fetchEvent p.code 316 5 ++ [⟨.write, p.frameStart, 8⟩]
  rcases localByte with desc | link
  · have low₈ : (p.frameStart + 8#64).toNat = p.frameStart.toNat + 8 :=
      localNat entry (offset := 8) (by decide)
    have low₁₆ : (p.frameStart + 16#64).toNat = p.frameStart.toNat + 16 :=
      localNat entry (offset := 16) (by decide)
    by_cases fits : address.toNat + 1 ≤ (p.frameStart + 8#64).toNat + 8
    · have inside : (⟨p.frameStart + 8#64, 8⟩ : Region).contains address 1 := ⟨desc.1, fits⟩
      exact writtenSameSpan (row := row₁) (by simp [row₁, readerSetupEvents, p])
        (List.mem_append_right _ (by simp)) (accessByteOfContains inside)
    · have lower := desc.1
      have upper := desc.2
      change address.toNat + 1 ≤ (p.frameStart + 8#64).toNat + 16 at upper
      have inside : (⟨p.frameStart + 16#64, 8⟩ : Region).contains address 1 := by
        change (p.frameStart + 16#64).toNat ≤ address.toNat ∧
          address.toNat + 1 ≤ (p.frameStart + 16#64).toNat + 8
        omega
      exact writtenSameSpan (row := row₂) (by simp [row₂, readerSetupEvents, p])
        (List.mem_append_right _ (by simp)) (accessByteOfContains inside)
  · exact writtenSameSpan (row := row₃) (by simp [row₃, readerSetupEvents, p])
      (List.mem_append_right _ (by simp [p])) (accessByteOfContains link)

theorem ownsByPrefix {p : Placement} {past trace : List (List Access)}
    (prove : ∀ previous row tail, trace = previous ++ row :: tail →
      ∀ access ∈ row, Owned p (past ++ previous) access) :
    OwnsRows p past trace := by
  induction trace generalizing past with
  | nil => exact .empty
  | cons row next ih =>
    refine .step (fun access member => by simpa only [List.append_nil] using prove [] row next rfl access member) (ih ?_)
    intro previous event tail split access member
    have full : row :: next = (row :: previous) ++ event :: tail := congrArg (List.cons row) split
    simpa only [List.append_assoc, List.singleton_append] using prove (row :: previous) event tail full access member

private theorem readerLeafOwned {start : Invocation} (entry : Entry start) {s : Cpu} {used : Nat}
    {encoded : List UInt8} {trace : List (List Access)} (ready : ReaderReady start s used encoded)
    (safe : accessesWithin (readerState start s used encoded).call trace)
    (past : List (List Access)) :
    OwnsRows start.place (past ++ readerSetupEvents start.place) trace := by
  apply ownsByPrefix
  intro pre row tail order operation occurs address lane
  have permitted := safe row (by rw [order]; simp) operation occurs
  obtain ⟨i, inside, rfl⟩ := lane
  rcases operation with ⟨kind, addr, width⟩
  cases kind with
  | fetch =>
    have area : start.place.readerCode ∈ start.place.codeRegions := by simp [Placement.codeRegions]
    exact ⟨_, area, laneInRegion (entry.codeValid area) permitted inside⟩
  | write =>
    have area : start.place.scratch ∈ start.place.mutable := by simp [Placement.mutable]
    have owned := localOwned entry (offset := 24) (width := 16) (by decide) (by decide)
    exact ⟨_, area, laneInRegion (entry.mutableValid area) (containsTrans owned permitted) inside⟩
  | read =>
    have scratch : start.place.scratch ∈ start.place.mutable := by simp [Placement.mutable]
    have readableSpan : start.place.framedBytes ∈ start.place.borrowed := by simp [Placement.borrowed]
    have writeMemory : (localSlot start.place 8 16).valid :=
      Snappy.GetUncompressedLength.X86_64.validSubregion (entry.mutableValid scratch)
        (localOwned entry (offset := 8) (width := 16) (by decide) (by decide))
    have linkMemory : (⟨start.place.frameStart, 8⟩ : Region).valid := by
      apply mappedValid
      have frame := entry.frameMapped
      change start.place.frameStart.toNat + 8 ≤ 2 ^ 47
      omega
    rcases permitted with descriptor | source | link
    · have inWord := laneInRegion writeMemory descriptor inside
      exact .inr (.inr ⟨.inl (containsTrans (localOwned entry (by decide : 8 + 16 ≤ 112) (by decide)) inWord),
        (readerLocalPrior entry (.inl inWord)).after.before⟩)
    · exact .inl ⟨_, readableSpan, laneInRegion (entry.borrowedValid readableSpan)
        (containsTrans ready.inputRange source) inside⟩
    · have inWord := laneInRegion linkMemory link inside
      have owned := localOwned entry (offset := 0) (width := 8) (by decide) (by decide)
      change start.place.scratch.contains (start.place.frameStart + 0#64) 8 at owned
      rw [BitVec.add_zero] at owned
      exact .inr (.inr ⟨.inl (containsTrans owned inWord), (readerLocalPrior entry (.inr inWord)).after.before⟩)

private theorem readerReturnOwned {start : Invocation} (entry : Entry start) {past : List (List Access)}
    {used : Nat} {encoded : List UInt8} :
    OwnsRows start.place (past ++ readerSetupEvents start.place ++ compressedReaderLeafEvents start.place used encoded)
      (readerReturnEvents start.place (SnappyReference.readLength encoded).isNone) := by
  cases value : SnappyReference.readLength encoded with
  | none =>
    simp only [Option.isNone, readerReturnEvents, ite_true, List.append_nil]
    exact .step (compressedFetchOwned entry (by decide)) (.step (compressedFetchOwned entry (by decide)) .empty)
  | some pair =>
    have slot24 (earlier : List (List Access)) :
        Owned start.place (past ++ readerSetupEvents start.place ++
          compressedReaderLeafEvents start.place used encoded ++ earlier)
          ⟨.read, start.place.frameStart + 24#64, 8⟩ := by
      apply ownsReadback entry (.inl (localOwned entry (offset := 24) (width := 8) (by decide) (by decide)))
      intro address lane
      apply Written.before
      apply Written.after
      apply writtenSameSpan (a := start.place.frameStart + 24#64) (width := 8) (row :=
        Snappy.ReadLength.X86_64.fetchEvent (readerBase start.place.code) 63 3 ++
          [⟨.write, start.place.frameStart + 24#64, 8⟩])
      · simp [compressedReaderLeafEvents, Snappy.ReadLength.X86_64.invocationEvents,
          Snappy.ReadLength.X86_64.epilogueEvents, value]
      · exact List.mem_append_right _ (by simp)
      · exact lane
    have slot32 (earlier : List (List Access)) :
        Owned start.place (past ++ readerSetupEvents start.place ++
          compressedReaderLeafEvents start.place used encoded ++ earlier)
          ⟨.read, start.place.frameStart + 32#64, 8⟩ := by
      apply ownsReadback entry (.inl (localOwned entry (offset := 32) (width := 8) (by decide) (by decide)))
      intro address lane
      apply Written.before
      apply Written.after
      apply writtenSameSpan (a := start.place.frameStart + 32#64) (width := 8) (row :=
        Snappy.ReadLength.X86_64.fetchEvent (readerBase start.place.code) 66 4 ++
          [⟨.write, start.place.frameStart + 32#64, 8⟩])
      · simp [compressedReaderLeafEvents, Snappy.ReadLength.X86_64.invocationEvents,
          Snappy.ReadLength.X86_64.epilogueEvents, value,
          show start.place.frameStart + 24#64 + 8#64 = start.place.frameStart + 32#64 by bv_omega]
      · exact List.mem_append_right _ (by simp)
      · exact lane
    simp only [Option.isNone, readerReturnEvents, Bool.false_eq_true, ite_false]
    refine .step (compressedFetchOwned entry (by decide)) (.step (compressedFetchOwned entry (by decide)) ?_)
    refine compressedRowOwned entry (by decide) ?_ (compressedRowOwned entry (by decide) ?_ .empty)
    · intro op member
      simp only [List.mem_singleton] at member
      subst op
      simpa only [List.append_assoc] using slot24 ([fetchEvent start.place.code 321 3] ++ [fetchEvent start.place.code 324 6])
    · intro op member
      simp only [List.mem_singleton] at member
      subst op
      simpa only [List.append_assoc, List.singleton_append] using slot32
        ([fetchEvent start.place.code 321 3, fetchEvent start.place.code 324 6] ++
          [fetchEvent start.place.code 330 5 ++ [⟨.read, start.place.frameStart + 24#64, 8⟩]])

theorem compressedReaderOwned {start : Invocation} (entry : Entry start) {s : Cpu} {used : Nat}
    {encoded : List UInt8} (ready : ReaderReady start s used encoded)
    (safe : accessesWithin (readerState start s used encoded).call (compressedReaderLeafEvents start.place used encoded))
    (past : List (List Access)) : OwnsRows start.place past (compressedReaderEvents start.place used encoded) := by
  exact (readerSetupOwned entry past).append ((readerLeafOwned entry ready safe past).append
    (readerReturnOwned entry))

theorem compressedReaderHeaderWritten {start : Invocation} (entry : Entry start)
    {used : Nat} {encoded : List UInt8} {a : Val}
    (inside : (localSlot start.place 8 16).contains a 1) :
    Written (compressedReaderEvents start.place used encoded) a :=
  (readerLocalPrior entry (.inl inside)).before

end Snappy.FrameUncompress.X86_64

import SnappyProofs.FrameCompress.RISCV64ScopeFixed
import SnappyProofs.FrameCompress.RISCV64RawCoverage

noncomputable section

set_option maxRecDepth 24000

namespace Snappy.FrameCompress.RISCV64
open LeanRV64D SnappyProofs.RISCV64Scalar
open Snappy.Compress.RISCV64
open Snappy.ReadLength.RISCV64 (Event Region Access containsOffset)
open Snappy.GetUncompressedLength.RISCV64 (containedAt)
open Snappy.UncompressBlock.RISCV64 (OwnsEvents Acquired)

local notation "WriteCovers" => Snappy.UncompressBlock.RISCV64.Covers

private theorem crcOffset {row : Snappy.Crc32c.RISCV64.Site}
    (belongs : row ∈ Snappy.Crc32c.RISCV64.sites) : row.offset + 4 ≤ 100 := by
  let sites := Snappy.Crc32c.RISCV64.sites
  have exactSize : ∀ i : Fin sites.length, sites[i.val].offset + 4 ≤ 100 := by decide +kernel
  obtain ⟨i, fits, eq⟩ := List.getElem_of_mem belongs
  exact eq ▸ exactSize ⟨i,fits⟩

private theorem crcEvent {s : Invocation} (entry : Entry rawImage s) (past : List Event)
    (row : Snappy.Crc32c.RISCV64.Site) (belongs : row ∈ Snappy.Crc32c.RISCV64.sites)
    (reads writes : List (Addr × Nat))
    (readable : ∀ a ∈ reads, Readable s.place a.1 a.2)
    (writable : ∀ a ∈ writes, Writable s.place a.1 a.2)
    (owned : ∀ a ∈ reads, ∀ i < a.2,
      Borrowed s.place (a.1 + BitVec.ofNat 64 i) 1 ∨ WriteCovers past (a.1 + BitVec.ofNat 64 i)) :
    Scoped s past [checksumObserved (Snappy.Crc32c.RISCV64.siteEvent (crcBase s.place.code) row reads writes)] := by
  have codeValid := entry.valid s.place.crcCode (by simp [Placement.executable])
  have codeBound := crcOffset belongs
  let event := Snappy.Crc32c.RISCV64.siteEvent (crcBase s.place.code) row reads writes
  have fetch : ∀ access ∈ event.fetch.map (fun a => (⟨.fetch,a.1,a.2⟩ : Access)), AccessWithin s access := by
    intro a all
    have same : event.fetch.map (fun a => (⟨.fetch,a.1,a.2⟩ : Access)) =
        Snappy.ReadLength.RISCV64.instructionFetch (crcBase s.place.code + BitVec.ofNat 64 row.offset)
          row.encoding.bytes.length := by
      let pc := crcBase s.place.code + BitVec.ofNat 64 row.offset
      change (Snappy.Crc32c.RISCV64.fetchGranules pc row.encoding).map _ = _
      cases h : row.encoding with
      | compressed word =>
        change _ = Snappy.ReadLength.RISCV64.instructionFetch pc (Snappy.ReadLength.RISCV64.Encoding.compressed word).width
        rw [← Snappy.ReadLength.RISCV64.fetchAccesses_schedule pc (.compressed word)]
        simp only [Snappy.Crc32c.RISCV64.fetchGranules, Snappy.ReadLength.RISCV64.fetchAccesses]
        split <;> rfl
      | base word =>
        change _ = Snappy.ReadLength.RISCV64.instructionFetch pc (Snappy.ReadLength.RISCV64.Encoding.base word).width
        rw [← Snappy.ReadLength.RISCV64.fetchAccesses_schedule pc (.base word)]
        simp only [Snappy.Crc32c.RISCV64.fetchGranules, Snappy.ReadLength.RISCV64.fetchAccesses]
        split <;> rfl
    rw [same] at all
    obtain ⟨kind, bounds⟩ := fetchRange codeValid codeBound a all
    unfold AccessWithin
    rw [kind]
    exact ⟨s.place.crcCode, by simp [Placement.executable], bounds⟩
  apply Scoped.singleton
  · intro a member
    change a ∈ (event.fetch.map (fun a => (⟨.fetch,a.1,a.2⟩ : Access))) ++
      (reads.map (fun a => (⟨.read,a.1,a.2⟩ : Access))) ++
      (writes.map (fun a => (⟨.write,a.1,a.2⟩ : Access))) at member
    simp only [List.mem_append] at member
    rcases member with (retired | input) | modified
    · exact fetch a retired
    · obtain ⟨word, listed, rfl⟩ := List.mem_map.mp input
      exact readable word listed
    · obtain ⟨word, listed, rfl⟩ := List.mem_map.mp modified
      exact writable word listed
  · intro a member kind i inside
    change a ∈ (event.fetch.map (fun a => (⟨.fetch,a.1,a.2⟩ : Access))) ++
      (reads.map (fun a => (⟨.read,a.1,a.2⟩ : Access))) ++
      (writes.map (fun a => (⟨.write,a.1,a.2⟩ : Access))) at member
    simp only [List.mem_append] at member
    rcases member with (retired | input) | modified
    · obtain ⟨word, listed, rfl⟩ := List.mem_map.mp retired
      cases kind
    · obtain ⟨word, listed, rfl⟩ := List.mem_map.mp input
      exact owned word listed i inside
    · obtain ⟨word, listed, rfl⟩ := List.mem_map.mp modified
      cases kind

private theorem crcOrdinary {s : Invocation} (entry : Entry rawImage s) (past : List Event)
    (rows : List Snappy.Crc32c.RISCV64.Site) (known : ∀ row ∈ rows, row ∈ Snappy.Crc32c.RISCV64.sites) :
    Scoped s past ((rows.map (Snappy.Crc32c.RISCV64.siteEvent (crcBase s.place.code) ·)).map checksumObserved) := by
  induction rows generalizing past with
  | nil => exact Scoped.empty _ _
  | cons row tail ih =>
    exact (crcEvent entry past row (known row List.mem_cons_self) [] [] (by simp) (by simp) (by simp)).append
      (ih _ (fun r h => known r (List.mem_cons_of_mem _ h)))

private theorem crcLoop {s : Invocation} (entry : Entry rawImage s) (position width : Nat)
    (fits : position + width ≤ s.place.bytes.length) (past : List Event) (bytes : List UInt8)
    (word : Snappy.Crc32c.RISCV64.Word) (offset : Nat) (extent : offset + bytes.length ≤ width) :
    Scoped s past ((Snappy.Crc32c.RISCV64.loopEvents (crcBase s.place.code)
      (chunkAddress s.place position + BitVec.ofNat 64 offset) word bytes).map checksumObserved) := by
  induction bytes generalizing offset past word with
  | nil =>
    exact crcEvent entry past (Snappy.Crc32c.RISCV64.slot ⟨8, by decide⟩)
      (Snappy.Crc32c.RISCV64.slot_mem _) [] [] (by simp) (by simp) (by simp)
  | cons byte rest ih =>
    let address := chunkAddress s.place position + BitVec.ofNat 64 offset
    let index := Snappy.Crc32c.RISCV64.byteIndex word byte
    let table := s.place.crcTable.base + BitVec.ofNat 64 (4 * index.toNat)
    have validTable := entry.valid s.place.crcTable (by simp)
    have indexFits := index.isLt
    have tableRange : s.place.crcTable.contains table 4 :=
      containsOffset validTable (by change 4 * index.toNat + 4 ≤ 1024; omega) (by decide)
    have payload : s.place.payload.contains address 1 := loadPayload entry fits (by simp at extent; omega)
    have sourceRead : Readable s.place address 1 := .inl (.inr (.inl payload))
    have tableRead : Readable s.place table 4 := .inl (.inr (.inr (.inr (.inr tableRange))))
    have guard := crcEvent entry past (Snappy.Crc32c.RISCV64.slot ⟨8, by decide⟩)
      (Snappy.Crc32c.RISCV64.slot_mem _) [] [] (by simp) (by simp) (by simp)
    simp only [Snappy.Crc32c.RISCV64.loopEvents, List.map_append, Snappy.Crc32c.RISCV64.guardEvents,
      Snappy.Crc32c.RISCV64.bodyEvents, List.map_cons, List.map_nil]
    refine guard.append (Scoped.append (first := [_]) ?_ ?_)
    · apply crcEvent entry _ _ (Snappy.Crc32c.RISCV64.slot_mem _) [(address,1)] []
      · intro a h
        obtain rfl := List.mem_singleton.mp h
        exact sourceRead
      · simp
      · intro a h i lane
        obtain rfl := List.mem_singleton.mp h
        have zero : i = 0 := by change i < 1 at lane; omega
        subst i
        change Borrowed s.place (address + 0#64) 1 ∨ _
        rw [BitVec.add_zero]
        exact .inl (.inr (.inl payload))
    · refine Scoped.append (first := (Snappy.Crc32c.RISCV64.selectSites.map
        (Snappy.Crc32c.RISCV64.siteEvent (crcBase s.place.code) ·)).map checksumObserved) ?_ ?_
      · exact crcOrdinary entry _ _ (fun _ h => List.mem_of_mem_drop (List.mem_of_mem_take h))
      · refine Scoped.append (first := [_]) ?_ ?_
        · apply crcEvent entry _ _ (Snappy.Crc32c.RISCV64.slot_mem _) [(table,4)] []
          · intro a h
            obtain rfl := List.mem_singleton.mp h
            exact tableRead
          · simp
          · intro a h i lane
            obtain rfl := List.mem_singleton.mp h
            exact .inl (.inr (.inr (.inr (.inr (containedAt validTable tableRange lane).2))))
        · refine Scoped.append (first := (Snappy.Crc32c.RISCV64.updateSites.map
            (Snappy.Crc32c.RISCV64.siteEvent (crcBase s.place.code) ·)).map checksumObserved) ?_ ?_
          · exact crcOrdinary entry _ _ (fun _ h => List.mem_of_mem_drop (List.mem_of_mem_take h))
          · refine Scoped.append (first := [_]) ?_ ?_
            · exact crcEvent entry _ (Snappy.Crc32c.RISCV64.slot ⟨18, by decide⟩)
                (Snappy.Crc32c.RISCV64.slot_mem _) [] [] (by simp) (by simp) (by simp)
            · have shifted : chunkAddress s.place position + BitVec.ofNat 64 offset + 1#64 =
                  chunkAddress s.place position + BitVec.ofNat 64 (offset + 1) := by
                rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat]
              rw [shifted]
              exact ih _ (SnappyProofs.Crc32c.linkedTableStep word byte) (offset + 1)
                (by simp at extent; omega)

private theorem stackWordCoverage {s : Invocation} (entry : Entry rawImage s) (past : List Event) (offset : Nat)
    (fits : offset + 8 ≤ 112) (row : Snappy.Crc32c.RISCV64.Site) (known : row ∈ Snappy.Crc32c.RISCV64.sites)
    (written : WritesSpan past (s.place.stackAt offset) 8) :
    Scoped s past [checksumObserved (Snappy.Crc32c.RISCV64.siteEvent (crcBase s.place.code)
      row [(s.place.stackAt offset,8)] [])] := by
  apply crcEvent entry past row known
  · intro a h
    obtain rfl := List.mem_singleton.mp h
    exact .inr (.inl (stackWithin entry fits (by change 0 < 8; decide)))
  · simp
  · intro a h i lane
    obtain rfl := List.mem_singleton.mp h
    exact .inr (written i lane)

theorem scopeCRC {s : Invocation} (entry : Entry rawImage s) (past : List Event)
    {cur : Cursor s} {position width : Nat} (ready : CRCReady s cur position width)
    (source : WritesSpan past (s.place.stackAt 80) 8) (count : WritesSpan past (s.place.stackAt 88) 8) :
    Scoped s past (crcTrace cur position width) := by
  unfold crcTrace Snappy.Crc32c.RISCV64.schedule
  simp only [List.map_append]
  refine Scoped.append ?_ (Scoped.append ?_ ?_)
  · unfold Snappy.Crc32c.RISCV64.setupEvents
    rw [ready.pc, ready.descriptor, stackAt_add]
    simp only [List.map_append]
    have first := stackWordCoverage entry past 80 (by decide) (Snappy.Crc32c.RISCV64.slot ⟨0, by decide⟩)
      (Snappy.Crc32c.RISCV64.slot_mem _) source
    refine first.append (Scoped.append (first := [_]) ?_ ?_)
    · exact stackWordCoverage entry _ 88 (by decide) (Snappy.Crc32c.RISCV64.slot ⟨1, by decide⟩)
        (Snappy.Crc32c.RISCV64.slot_mem _) count.extend
    · exact crcOrdinary entry _ _ (fun _ h => List.mem_of_mem_drop (List.mem_of_mem_take h))
  · rw [ready.pc, crc_source_word ready]
    have len : (chunkBytes s.place position width).data.toList.length = width := by
      rw [Array.length_toList]
      exact chunkBytes_size ready.fits
    have initial : chunkAddress s.place position = chunkAddress s.place position + BitVec.ofNat 64 0 :=
      (BitVec.add_zero _).symm
    rw [initial]
    exact crcLoop entry position width ready.fits _ (chunkBytes s.place position width).data.toList 0xffffffff#32 0
      (by rw [len, Nat.zero_add]; exact Nat.le_refl _)
  · unfold Snappy.Crc32c.RISCV64.suffixEvents
    simp only [ready.pc, ready.output, List.map_append]
    refine Scoped.append ?_ (Scoped.append (first := [_]) ?_ ?_)
    · exact crcOrdinary entry _ _ (fun _ h => List.mem_of_mem_drop (List.mem_of_mem_take h))
    · apply crcEvent entry _ _ (Snappy.Crc32c.RISCV64.slot_mem _) [] [(s.place.stackAt 96,8)]
      · simp
      · intro a one
        obtain rfl := List.mem_singleton.mp one
        exact .inl (stackWithin entry (by decide : 96 + 8 ≤ 112) (by change 0 < 8; decide))
      · simp
    · apply crcOrdinary entry _ [Snappy.Crc32c.RISCV64.slot ⟨30,by decide⟩,Snappy.Crc32c.RISCV64.slot ⟨31,by decide⟩]
      intro row member
      simp only [List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl <;> exact Snappy.Crc32c.RISCV64.slot_mem _

theorem crcWrites {s : Invocation} {cur : Cursor s} {position width : Nat}
    (ready : CRCReady s cur position width) : WritesSpan (crcTrace cur position width) (s.place.stackAt 96) 8 := by
  intro i bound
  let row := Snappy.Crc32c.RISCV64.slot ⟨29, by decide⟩
  let ev := Snappy.Crc32c.RISCV64.siteEvent (crcBase s.place.code) row [] [(s.place.stackAt 96,8)]
  let op : Access := ⟨.write,s.place.stackAt 96,8⟩
  have issued : checksumObserved ev ∈ crcTrace cur position width := by
    unfold crcTrace Snappy.Crc32c.RISCV64.schedule
    apply List.mem_map_of_mem
    apply List.mem_append_right
    apply List.mem_append_right
    rw [ready.pc, ready.output, Snappy.Crc32c.RISCV64.suffixEvents]
    exact List.mem_append_right _ List.mem_cons_self
  refine ⟨_, issued, op, ?_, rfl, i, bound, rfl⟩
  unfold checksumObserved
  exact List.mem_append_right _ List.mem_cons_self

end Snappy.FrameCompress.RISCV64

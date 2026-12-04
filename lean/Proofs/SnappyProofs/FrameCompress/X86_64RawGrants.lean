import SnappyProofs.FrameCompress.X86_64RawRowsGrants
import SnappyProofs.FrameCompress.X86_64RoundSchedule

namespace Snappy.FrameCompress.X86_64

open X86
open Snappy.ReadLength.X86_64 (Access AccessKind)
open Snappy.CompressBlock.X86_64 (Extent Site InitialKnown inputExtent descriptorExtent cursorExtent returnExtent
  tableExtent outputExtent stackExtent CallReadByte CallWriteByte ContainsByte KnownAfter)

set_option maxHeartbeats 4000000

private theorem EncoderLayout.writable_workspace {s : Invocation} {start : Cpu} {position width groups : Nat}
    (layout : EncoderLayout s start position width groups) {a : Val}
    (hit : s.place.workspace.contains a) : writes s a := by
  have roomy : s.place.workspace.width = s.place.scratchCapacity := by
    have need := layout.scratchBound
    unfold Placement.workspace
    simp only
    omega
  exact .inr (.inl (by
    change ContainsByte s.place.scratch s.place.scratchCapacity a
    rw [← roomy]
    exact hit))

theorem EncoderLayout.write_owned {s : Invocation} {start : Cpu} {position width groups : Nat}
    (layout : EncoderLayout s start position width groups) {a : Val}
    (hit : CallWriteByte start a) : writes s a := by
  obtain ⟨span, occurs, h⟩ := hit
  simp only [List.mem_cons, List.not_mem_nil, or_false] at occurs
  rcases occurs with rfl | rfl | rfl | rfl
  · rw [layout.output_slice] at h
    exact layout.writable_workspace (slice_contains (output_fits layout) h)
  · rw [layout.cursor_slice] at h
    exact .inl (slice_contains (by change 88 + 8 ≤ 152; decide) h)
  · rw [layout.table_slice] at h
    exact layout.writable_workspace (slice_contains (table_fits layout) h)
  · rw [layout.stack_slice] at h
    exact .inl (slice_contains (by change 0 + 56 ≤ 152; decide) h)

theorem EncoderLayout.read_owned {s : Invocation} {start : Cpu} {position width groups : Nat}
    (layout : EncoderLayout s start position width groups) {a : Val}
    (hit : CallReadByte start a) : borrowedReads s a ∨ writes s a := by
  obtain ⟨span, occurs, h⟩ := hit
  simp only [List.mem_cons, List.not_mem_nil, or_false] at occurs
  rcases occurs with rfl | rfl | rfl | rfl | rfl | rfl
  · rw [layout.input_slice] at h
    exact .inl (.inr (.inl (slice_contains layout.inputBound h)))
  · rw [layout.descriptor_slice] at h
    exact .inr (.inl (slice_contains (by change 64 + 16 ≤ 152; decide) h))
  · rw [layout.cursor_slice] at h
    exact .inr (.inl (slice_contains (by change 88 + 8 ≤ 152; decide) h))
  · rw [layout.return_slice] at h
    exact .inr (.inl (slice_contains (by change 56 + 8 ≤ 152; decide) h))
  · rw [layout.table_slice] at h
    exact .inr (layout.writable_workspace (slice_contains (table_fits layout) h))
  · rw [layout.stack_slice] at h
    exact .inr (.inl (slice_contains (by change 0 + 56 ≤ 152; decide) h))

def EncoderSeed (s : Invocation) (a : Val) : Prop :=
  (slice s.place.stack 64 16).contains a ∨ (slice s.place.stack 88 8).contains a ∨
    (slice s.place.stack 56 8).contains a

theorem EncoderLayout.initial_owned {s : Invocation} {start : Cpu} {position width groups : Nat}
    (layout : EncoderLayout s start position width groups) {a : Val}
    (hit : InitialKnown start a) : borrowedReads s a ∨ EncoderSeed s a := by
  rcases hit with input | desc | cursor | link
  · rw [layout.input_slice] at input
    exact .inl (.inr (.inl (slice_contains layout.inputBound input)))
  · exact .inr (.inl (layout.descriptor_slice ▸ desc))
  · exact .inr (.inr (.inl (layout.cursor_slice ▸ cursor)))
  · exact .inr (.inr (.inr (layout.return_slice ▸ link)))

theorem raw_access_seen {events : List Snappy.CompressBlock.X86_64.Access} {event : Access}
    (saw : event ∈ encoderAccesses events) : asRaw event ∈ events := by
  obtain ⟨physical, known, representation⟩ := List.mem_filterMap.mp saw
  cases physical <;> simp at representation
  all_goals subst event; exact known

theorem EncodedBlock.grants {s : Invocation} {start finish : Cpu} {position width groups : Nat}
    {result : ByteArray} {events : List Observation} (block : EncodedBlock s start finish position width groups result events)
    (layout : EncoderLayout s start position width groups) {known : Val → Prop}
    (seed : ∀ a, EncoderSeed s a → known a)
    (path : LinkedPath s.place.code start finish events) :
    Grants s known (events.map Observation.accesses) := by
  obtain ⟨raw, _, allowed, _, scopeProof, _, _, converted⟩ := block.measured
  obtain ⟨linked, n, _⟩ := encoder_grouped scopeProof.run
  have grouped := (path.deterministic linked n.symm).2
  intro prev row tail shape event seen a lane
  obtain ⟨before, current, rest, full, atRow, prevEq⟩ :
      ∃ before current rest, events = before ++ current :: rest ∧ current.accesses = row ∧
        before.map Observation.accesses = prev := by
    let before := events.take prev.length
    let after := events.drop prev.length
    have afterRows : after.map Observation.accesses = row :: tail := by
      change (events.drop prev.length).map Observation.accesses = row :: tail
      rw [List.map_drop, shape, List.drop_left]
    cases ea : after with
    | nil => simp [ea] at afterRows
    | cons current rest =>
      have eq := List.cons.inj (by simpa only [ea, List.map_cons] using afterRows)
      exact ⟨before, current, rest, ea ▸ (List.take_append_drop prev.length events).symm,
        eq.1, by
          change (events.take prev.length).map Observation.accesses = prev
          rw [List.map_take, shape, List.take_left]⟩
  have listed : event ∈ current.accesses := atRow ▸ seen
  have flat : event ∈ encoderAccesses raw := by
    rw [← converted]
    exact List.mem_flatMap.mpr ⟨current, by rw [full]; simp, listed⟩
  have evidence := raw_access_seen flat
  obtain ⟨i, hi, eq⟩ := lane
  have here : i < event.width := hi
  have history := block.history
  cases mode : event.kind
  · have fetch : Snappy.CompressBlock.X86_64.Access.fetch event.address event.width ∈ raw := by
      simpa [asRaw, mode] using evidence
    rw [eq]
    exact ⟨s.place.encoder, by simp [Placement.codeRegions], scopeProof.run.fetch_extent fetch i here⟩
  · have read : Snappy.CompressBlock.X86_64.Access.read event.address event.width ∈ raw := by
      simpa [asRaw, mode] using evidence
    have good := layout.read_owned (allowed _ read i here)
    rw [← eq] at good
    rcases good with borrowed | owned
    · exact .inl borrowed
    have unmixed : ∀ w ∈ current.accesses, w.kind ≠ .write :=
      raw_trace_unmixed scopeProof.run (by rw [← grouped, full]; simp) listed mode
    have permission := history_row_read history full unmixed listed mode ⟨i, hi, eq⟩
    rcases permission with initial | earlier
    · rcases layout.initial_owned initial with borrowed | privateByte
      · exact .inl borrowed
      · exact .inr ⟨owned, .inl (seed a privateByte)⟩
    · obtain ⟨past, noticed, other, otherIn, isWrite, inside⟩ := earlier
      exact .inr ⟨owned, .inr ⟨past.accesses, prevEq ▸ List.mem_map_of_mem noticed, other, otherIn, isWrite, inside⟩⟩
  · have written : Snappy.CompressBlock.X86_64.Access.write event.address event.width ∈ raw := by
      simpa [asRaw, mode] using evidence
    rw [eq]
    exact layout.write_owned (allowed _ written i here)

theorem EncodedBlock.output_written {s : Invocation} {start finish : Cpu} {position width groups : Nat}
    {result : ByteArray} {events : List Observation}
    (block : EncodedBlock s start finish position width groups result events)
    (layout : EncoderLayout s start position width groups)
    (entry : Entry s) {a : Val}
    (hit : ContainsByte (s.place.scratch + BitVec.ofNat 64 (32776 + groups)) result.size a) :
    WrittenRows (events.map Observation.accesses) a := by
  have lane : ContainsByte (Snappy.CompressBlock.X86_64.outputBase start) result.size a := by
    rw [layout.output]
    exact hit
  obtain ⟨raw, _, _, actual, covered⟩ := block.coverage
  rcases covered a lane with old | written
  · have fits := block.encoding.1
    rw [chunk_size layout.inputBound] at fits
    have window : (outputExtent start).contains a := by
      rw [layout.output_slice]
      exact Snappy.CompressBlock.X86_64.ContainsByte.widen hit fits
    have apart := (layout.callEntry entry).separation.output
    rcases old with source | descriptor | cursor | returnLink
    · exact (apart _ (by simp) _ window source).elim
    · exact (apart _ (by simp) _ window descriptor).elim
    · exact (apart _ (by simp) _ window cursor).elim
    · exact (apart _ (by simp) _ window returnLink).elim
  · obtain ⟨base, n, saw, byte⟩ := written
    have transformed : (⟨.write, base, n⟩ : Access) ∈ encoderAccesses raw :=
      List.mem_filterMap.mpr ⟨.write base n, saw, rfl⟩
    rw [actual] at transformed
    obtain ⟨row, inTrace, inRow⟩ := List.mem_flatMap.mp transformed
    exact ⟨row.accesses, List.mem_map_of_mem inTrace, _, inRow, rfl, byte⟩

end Snappy.FrameCompress.X86_64

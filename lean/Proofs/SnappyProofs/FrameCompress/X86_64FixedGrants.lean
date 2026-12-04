import SnappyProofs.FrameCompress.X86_64Grants

namespace Snappy.FrameCompress.X86_64
open X86
set_option maxHeartbeats 4000000
open Snappy.CompressBlock.X86_64 (Extent)

theorem grants_fixed {s : Invocation} {known : Val → Prop} {rows : List (List Snappy.ReadLength.X86_64.Access)}
    (each : ∀ row ∈ rows, ∀ event ∈ row, RowGrant s known event) : Grants s known rows := by
  intro previous row remaining exactRows event occurs
  apply RowGrant.mono (each row (by rw [exactRows]; simp) event occurs)
  exact fun _ knownByte => .inl knownByte

theorem fetch_wrapper {s : Invocation} {known : Val → Prop} {i n : Nat} (range : i + n ≤ 478) :
    RowGrant s known ⟨.fetch, s.place.code + BitVec.ofNat 64 i, n⟩ := by
  intro a lane
  exact ⟨s.place.wrapper, by simp [Placement.codeRegions], slice_contains (parent := s.place.wrapper) range lane⟩

theorem write_stack {s : Invocation} {known : Val → Prop} {localOffset n : Nat}
    (range : 64 + localOffset + n ≤ 152) :
    RowGrant s known ⟨.write, s.place.localBase + BitVec.ofNat 64 localOffset, n⟩ := by
  intro a lane
  have base : (slice s.place.stack (64 + localOffset) n).base =
      s.place.localBase + BitVec.ofNat 64 localOffset := by
    change s.place.entryStack - 152#64 + BitVec.ofNat 64 (64 + localOffset) = _
    rw [BitVec.ofNat_add]
    unfold Placement.localBase
    bv_omega
  have here : (slice s.place.stack (64 + localOffset) n).contains a := by
    obtain ⟨i, h, eq⟩ := lane
    exact ⟨i, h, by rw [base]; exact eq⟩
  exact .inl (slice_contains range here)

theorem write_below_stack {s : Invocation} {known : Val → Prop} {delta n : Nat}
    (fits : delta ≤ 152) (size : n ≤ delta) :
    RowGrant s known ⟨.write, s.place.entryStack - BitVec.ofNat 64 delta, n⟩ := by
  intro a lane
  have base : (slice s.place.stack (152 - delta) n).base =
      s.place.entryStack - BitVec.ofNat 64 delta := by
    change s.place.entryStack - 152#64 + BitVec.ofNat 64 (152 - delta) = _
    have sum := congrArg (BitVec.ofNat 64) (Nat.sub_add_cancel fits)
    rw [← BitVec.ofNat_add_ofNat] at sum
    bv_omega
  have here : (slice s.place.stack (152 - delta) n).contains a := by
    obtain ⟨i, h, eq⟩ := lane
    exact ⟨i, h, by rw [base]; exact eq⟩
  exact .inl (slice_contains (by change 152 - delta + n ≤ 152; omega) here)

theorem write_link {s : Invocation} {known : Val → Prop} :
    RowGrant s known ⟨.write, s.place.localBase - 8#64, 8⟩ := by
  have address : s.place.localBase - 8#64 = s.place.entryStack - 96#64 := by
    unfold Placement.localBase
    bv_omega
  rw [address]
  exact write_below_stack (delta := 96) (by decide) (by decide)

theorem write_output {s : Invocation} {known : Val → Prop} {offset n : Nat}
    (fits : offset + n ≤ s.place.outputCapacity) :
    RowGrant s known ⟨.write, s.place.target + BitVec.ofNat 64 offset, n⟩ := by
  intro _ lane
  exact .inr (.inr (slice_contains (offset := offset) fits lane))

theorem read_header {s : Invocation} {known : Val → Prop} {offset n : Nat}
    (fits : offset + n ≤ 24) :
    RowGrant s known ⟨.read, s.place.header + BitVec.ofNat 64 offset, n⟩ := by
  intro _ lane
  exact .inl (.inl (slice_contains (parent := s.place.inputHeader) fits lane))

theorem read_scratch_cap {s : Invocation} {known : Val → Prop} :
    RowGrant s known ⟨.read, s.place.scratch, 8⟩ :=
  fun _ lane => .inl (.inr (.inr (.inr (.inr (.inl lane)))))

theorem read_output_cap {s : Invocation} {known : Val → Prop} :
    RowGrant s known ⟨.read, s.place.target, 8⟩ :=
  fun _ lane => .inl (.inr (.inr (.inr (.inr (.inr lane)))))

theorem fetch_first {s : Invocation} {known : Val → Prop} {n : Nat} (fits : n ≤ 478) :
    RowGrant s known ⟨.fetch, s.place.code, n⟩ := by
  have h := fetch_wrapper (s := s) (known := known) (i := 0) (n := n) (by simpa only [Nat.zero_add] using fits)
  have zero : s.place.code + BitVec.ofNat 64 0 = s.place.code := BitVec.add_zero _
  rw [zero] at h
  exact h

local macro "fixed_event" : tactic =>
  `(tactic|(
    first
    | apply fetch_wrapper <;> decide
    | apply write_link
    | apply write_stack <;> decide
    | apply write_below_stack <;> decide
    | apply read_header <;> decide
    | exact read_scratch_cap
    | exact read_output_cap
    | apply fetch_first <;> decide
    | apply write_output
  ))

theorem grant_bank (s : Invocation) {known : Val → Prop} :
    Grants s known (bankTrace s.place.code s.place.entryStack) := by
  unfold bankTrace
  apply grants_fixed
  intro row rowIn event eventIn
  simp only [List.mem_cons, List.not_mem_nil, or_false] at rowIn
  rcases rowIn with eq | eq | eq | eq | eq | eq <;> subst row
  all_goals
    simp only [List.mem_cons, List.not_mem_nil, or_false] at eventIn
    (first | subst event | (rcases eventIn with eq | eq <;> subst event)) <;> fixed_event

theorem grant_headers (s : Invocation) {known : Val → Prop} :
    Grants s known (headerTrace s.place.code s.place.header) := by
  unfold headerTrace
  apply grants_fixed
  intro row rowIn event eventIn
  simp only [List.mem_cons, List.not_mem_nil, or_false] at rowIn
  rcases rowIn with eq | eq | eq | eq | eq | eq <;> subst row
  all_goals
    simp only [List.mem_cons, List.not_mem_nil, or_false] at eventIn
    (first | subst event | (rcases eventIn with eq | eq <;> subst event)) <;> fixed_event

theorem grant_scratch (s : Invocation) {known : Val → Prop} :
    Grants s known (scratchTrace s.place.code s.place.scratch) := by
  unfold scratchTrace
  apply grants_fixed
  intro row rowIn event eventIn
  simp only [List.mem_cons, List.not_mem_nil, or_false] at rowIn
  rcases rowIn with eq | eq <;> subst row
  all_goals
    simp only [List.mem_cons, List.not_mem_nil, or_false] at eventIn
    (first | subst event | (rcases eventIn with eq | eq <;> subst event)) <;> fixed_event

theorem grant_stream (s : Invocation) {known : Val → Prop} (room : 34 ≤ s.place.outputCapacity) :
    Grants s known (streamTrace s.place.code s.place.target) := by
  unfold streamTrace
  apply grants_fixed
  intro row rowIn event eventIn
  simp only [List.mem_cons, List.not_mem_nil, or_false] at rowIn
  rcases rowIn with eq | eq | eq | eq | eq | eq <;> subst row
  all_goals
    simp only [List.mem_cons, List.not_mem_nil, or_false] at eventIn
    (first | subst event | (rcases eventIn with eq | eq <;> subst event)) <;> fixed_event <;> omega

theorem grant_publish (s : Invocation) {known : Val → Prop} (room : 24 ≤ s.place.outputCapacity) :
    Grants s known (publishTrace s.place.code s.place.target) := by
  unfold publishTrace
  apply grants_fixed
  intro row rowIn event eventIn
  simp only [List.mem_cons, List.not_mem_nil, or_false] at rowIn
  rcases rowIn with eq | eq | eq | eq | eq | eq | eq <;> subst row
  all_goals
    simp only [List.mem_cons, List.not_mem_nil, or_false] at eventIn
    (first | subst event | (rcases eventIn with eq | eq <;> subst event)) <;> fixed_event <;> omega

theorem grant_crc_args (s : Invocation) {known : Val → Prop} :
    Grants s known (checksumCallTrace s.place.code s.place.localBase) := by
  unfold checksumCallTrace
  apply grants_fixed
  intro row rowIn event eventIn
  simp only [List.mem_cons, List.not_mem_nil, or_false] at rowIn
  rcases rowIn with eq | eq | eq | eq | eq | eq <;> subst row
  all_goals
    simp only [List.mem_cons, List.not_mem_nil, or_false] at eventIn
    (first | subst event | (rcases eventIn with eq | eq <;> subst event)) <;> fixed_event

theorem grant_raw_args (s : Invocation) {known : Val → Prop} :
    Grants s known (encoderCallTrace s.place.code s.place.localBase) := by
  unfold encoderCallTrace
  apply grants_fixed
  intro row rowIn event eventIn
  simp only [List.mem_cons, List.not_mem_nil, or_false] at rowIn
  rcases rowIn with eq | eq | eq | eq | eq <;> subst row
  all_goals
    simp only [List.mem_cons, List.not_mem_nil, or_false] at eventIn
    (first | subst event | (rcases eventIn with eq | eq <;> subst event)) <;> fixed_event

theorem grant_chunk_check (s : Invocation) {known : Val → Prop} :
    Grants s known (chunkCheckTrace s.place.code) := by
  unfold chunkCheckTrace
  apply grants_fixed
  intro row rowIn event eventIn
  simp only [List.mem_cons, List.not_mem_nil, or_false] at rowIn
  rcases rowIn with eq | eq <;> subst row
  all_goals
    simp only [List.mem_cons, List.not_mem_nil, or_false] at eventIn
    (first | subst event | (rcases eventIn with eq | eq <;> subst event)) <;> fixed_event

theorem grant_chunk_limit (s : Invocation) {known : Val → Prop} :
    Grants s known (chunkLimitTrace s.place.code) := by
  unfold chunkLimitTrace
  apply grants_fixed
  intro row rowIn event eventIn
  simp only [List.mem_cons, List.not_mem_nil, or_false] at rowIn
  rcases rowIn with eq | eq | eq | eq | eq <;> subst row
  all_goals
    simp only [List.mem_cons, List.not_mem_nil, or_false] at eventIn
    (first | subst event | (rcases eventIn with eq | eq <;> subst event)) <;> fixed_event

theorem Grants.nil (s : Invocation) (known : Val → Prop) : Grants s known [] := by
  apply grants_fixed
  simp

theorem grant_prefix (s : Invocation) {known : Val → Prop} : Grants s known (prefixTrace s) := by
  unfold prefixTrace
  apply Grants.append (grant_bank s)
  apply Grants.append (grant_headers s)
  apply Grants.append (grant_scratch s)
  split
  · exact Grants.nil s _
  · unfold outputGateTrace
    apply Grants.append
    · apply grants_fixed
      intro row rowIn event eventIn
      simp only [List.mem_cons, List.not_mem_nil, or_false] at rowIn
      rcases rowIn with eq | eq | eq | eq | eq | eq <;> subst row
      all_goals
        simp only [List.mem_cons, List.not_mem_nil, or_false] at eventIn
        (first | subst event | (rcases eventIn with eq | eq <;> subst event)) <;> fixed_event
    · split
      · exact Grants.nil s _
      · apply grants_fixed
        intro row rowIn event eventIn
        simp only [List.mem_cons, List.not_mem_nil, or_false] at rowIn
        rcases rowIn with eq | eq <;> subst row
        all_goals
          simp only [List.mem_cons, List.not_mem_nil, or_false] at eventIn
          (first | subst event | (rcases eventIn with eq | eq <;> subst event)) <;> fixed_event

theorem read_saved_bank {s : Invocation} {known : Val → Prop} {offset n : Nat}
    (lo : 40 ≤ offset) (hi : offset + n ≤ 88) (seed : ∀ a, (savedBank s).contains a → known a) :
    RowGrant s known ⟨.read, s.place.localBase + BitVec.ofNat 64 offset, n⟩ := by
  intro a lane
  have base : (slice (slice s.place.stack 104 48) (offset - 40) n).base =
      s.place.localBase + BitVec.ofNat 64 offset := by
    have shifted := congrArg (BitVec.ofNat 64) (Nat.sub_add_cancel lo)
    rw [← BitVec.ofNat_add_ofNat] at shifted
    change s.place.entryStack - 152#64 + 104#64 + BitVec.ofNat 64 (offset - 40) = _
    unfold Placement.localBase
    bv_omega
  have region : (slice (slice s.place.stack 104 48) (offset - 40) n).contains a := by
    obtain ⟨i, h, eq⟩ := lane
    exact ⟨i, h, by rw [base]; exact eq⟩
  have atBank : (savedBank s).contains a := slice_contains (by change offset - 40 + n ≤ 48; omega) region
  exact .inr ⟨.inl (slice_contains (parent := s.place.stack) (by change 104 + 48 ≤ 152; decide) atBank), seed a atBank⟩

theorem read_return {s : Invocation} {known : Val → Prop} :
    RowGrant s known ⟨.read, s.place.localBase + 88#64, 8⟩ := by
  have address : s.place.localBase + 88#64 = s.place.entryStack := by
    unfold Placement.localBase
    bv_omega
  rw [address]
  exact fun _ lane => .inl (.inr (.inr (.inr (.inl lane))))

theorem grant_restore (s : Invocation) {known : Val → Prop}
    (seed : ∀ a, (savedBank s).contains a → known a) :
    Grants s known (restoreTrace s.place.code s.place.localBase) := by
  unfold restoreTrace
  apply grants_fixed
  intro row rowIn event eventIn
  simp only [List.mem_cons, List.not_mem_nil, or_false] at rowIn
  rcases rowIn with eq | eq | eq | eq | eq | eq | eq | eq <;> subst row <;>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at eventIn
  · subst event
    exact fetch_wrapper (i := 463) (by decide)
  · rcases eventIn with eq | eq <;> subst event
    · exact fetch_wrapper (i := 467) (by decide)
    · exact read_saved_bank (offset := 40) (by decide) (by decide) seed
  · rcases eventIn with eq | eq <;> subst event
    · exact fetch_wrapper (i := 469) (by decide)
    · exact read_saved_bank (offset := 48) (by decide) (by decide) seed
  · rcases eventIn with eq | eq <;> subst event
    · exact fetch_wrapper (i := 471) (by decide)
    · exact read_saved_bank (offset := 56) (by decide) (by decide) seed
  · rcases eventIn with eq | eq <;> subst event
    · exact fetch_wrapper (i := 473) (by decide)
    · exact read_saved_bank (offset := 64) (by decide) (by decide) seed
  · rcases eventIn with eq | eq <;> subst event
    · exact fetch_wrapper (i := 475) (by decide)
    · exact read_saved_bank (offset := 72) (by decide) (by decide) seed
  · rcases eventIn with eq | eq <;> subst event
    · exact fetch_wrapper (i := 476) (by decide)
    · exact read_saved_bank (offset := 80) (by decide) (by decide) seed
  · rcases eventIn with eq | eq <;> subst event
    · exact fetch_wrapper (i := 477) (by decide)
    · exact read_return

theorem grant_refusal (s : Invocation) {known : Val → Prop}
    (seed : ∀ a, (savedBank s).contains a → known a) : Grants s known (refusalTrace s) := by
  unfold refusalTrace
  apply Grants.append
  · apply grants_fixed
    intro row rowIn event eventIn
    simp only [List.mem_cons, List.not_mem_nil, or_false] at rowIn
    rcases rowIn with eq <;> subst row
    all_goals
      simp only [List.mem_cons, List.not_mem_nil, or_false] at eventIn
      (first | subst event | (rcases eventIn with eq | eq <;> subst event)) <;> fixed_event
  · exact grant_restore s (fun a hit => .inl (seed a hit))

theorem the_bank_written (s : Invocation) {a : Val} (hit : (savedBank s).contains a) :
    WrittenRows (bankTrace s.place.code s.place.entryStack) a := by
  obtain ⟨i, hi, eq⟩ := hit
  change i < 48 at hi
  change a = s.place.entryStack - 152#64 + 104#64 + BitVec.ofNat 64 i at eq
  have inside (off : Nat) (before : off ≤ i) (after : i < off + 8) {loc : Val}
      (location : loc = s.place.entryStack - 152#64 + 104#64 + BitVec.ofNat 64 off) :
      byteOf ⟨.write, loc, 8⟩ a := by
    have diff := congrArg (BitVec.ofNat 64) (Nat.add_sub_of_le before)
    rw [← BitVec.ofNat_add_ofNat] at diff
    exact ⟨i - off, by change i - off < 8; omega, by rw [eq, location]; bv_omega⟩
  have written (idx : Nat) (bound : idx < 6) (displacement : Nat)
      (off : Nat) (before : off ≤ i) (after : i < off + 8)
      (event : (⟨.write, s.place.entryStack - BitVec.ofNat 64 displacement, 8⟩ : Snappy.ReadLength.X86_64.Access) ∈
        (bankTrace s.place.code s.place.entryStack)[idx]'(by simpa [bankTrace] using bound))
      (base : s.place.entryStack - BitVec.ofNat 64 displacement =
        s.place.entryStack - 152#64 + 104#64 + BitVec.ofNat 64 off) :
      WrittenRows (bankTrace s.place.code s.place.entryStack) a := by
    refine ⟨_, List.getElem_mem _, _, event, rfl, inside off before after base⟩
  by_cases h8 : i < 8
  · exact written 5 (by decide) 48 0 (by omega) h8 (by simp [bankTrace]) (by bv_omega)
  by_cases h16 : i < 16
  · exact written 4 (by decide) 40 8 (by omega) h16 (by simp [bankTrace]) (by bv_omega)
  by_cases h24 : i < 24
  · exact written 3 (by decide) 32 16 (by omega) h24 (by simp [bankTrace]) (by bv_omega)
  by_cases h32 : i < 32
  · exact written 2 (by decide) 24 24 (by omega) h32 (by simp [bankTrace]) (by bv_omega)
  by_cases h40 : i < 40
  · exact written 1 (by decide) 16 32 (by omega) h40 (by simp [bankTrace]) (by bv_omega)
  exact written 0 (by decide) 8 40 (by omega) hi (by simp [bankTrace]) (by bv_omega)

end Snappy.FrameCompress.X86_64

import SnappyProofs.CompressBlock.X86_64CertifiedRound

namespace Snappy.CompressBlock.X86_64

open X86

structure ReadyMatch (p : BlockPlacement) (s : Cpu) (level : Nat) : Prop where
  phase : MatchEntry p.code s
  word : MatchedWord s
  table : PriorTable s.mem p.table (tableCapacity level) (s.regs.r14.toNat + 1)
  margin : s.regs.r12.toNat = p.length - 15
  shift : s.regs.rcx.toNat = tableShift level

inductive SearchPhase (p : BlockPlacement) (s : Cpu) (level : Nat) : Prop where
  | scanning (pc : s.rip = p.code + 129#64) (state : ProbeState s level)
  | matched (ready : ReadyMatch p s level)

inductive ScanDispatch (p : BlockPlacement) (s : Cpu) (level : Nat) : Prop where
  | tail (pc : s.rip = p.code + 570#64)
  | matched (ready : ReadyMatch p s level)

private theorem inputSize {p : BlockPlacement} {s : Cpu} {input output : ByteArray} (body : BodyState p s input output) :
    input.size = p.length := by rw [← body.source, inputView_size]

private theorem budget_fits {p : BlockPlacement} {s : Cpu} {input output : ByteArray} (body : BodyState p s input output) :
    output.size ≤ SnappyReference.blockBound p.length := by
  have fits := body.encoder.inRange
  rw [inputSize body] at fits
  have used := body.encoder.budget
  unfold SnappyReference.blockBound
  omega

private theorem table_preserves_body {p : BlockPlacement} {s t : Cpu} {input output : ByteArray} {slots : Nat}
    (g : Geometry p) (body : BodyState p s input output) (layouts : LayoutStable s t)
    (live : t.ms = none) (image : ImageLoaded p.code t.mem) (samePending : t.regs.r13 = s.regs.r13)
    (within : slots ≤ 16384) (frame : OutsideTableFrame p.table slots s.mem t.mem) :
    BodyState p t input output := by
  refine ⟨live, image, body.registers.follow layouts, ?_, ?_, ?_⟩
  · exact (BodyFrame.source g (BodyFrame.table within frame) (Nat.zero_le _)).trans body.source
  · rw [← body.contents]
    apply spanBytes_eq_of_reads
    intro i hi
    apply frame
    intro j hj
    exact g.tableOutput i (Nat.lt_of_lt_of_le hi (budget_fits body)) j (Nat.lt_of_lt_of_le hj within)
  · rw [samePending]
    exact body.encoder

private theorem probe_layout {s t : Cpu} (saved : probeSaved t.regs = probeSaved s.regs) :
    LayoutStable s t := by
  constructor
  · change (probeSaved t.regs).r8 = (probeSaved s.regs).r8; exact congrArg Regs.r8 saved
  · change (probeSaved t.regs).r9 = (probeSaved s.regs).r9; exact congrArg Regs.r9 saved
  · change (probeSaved t.regs).r10 = (probeSaved s.regs).r10; exact congrArg Regs.r10 saved
  · change (probeSaved t.regs).rsi = (probeSaved s.regs).rsi; exact congrArg Regs.rsi saved
  · change (probeSaved t.regs).rsp = (probeSaved s.regs).rsp; exact congrArg Regs.rsp saved

/-- Resolve a search phase to a checked match or the final literal,
preserving the prior output certificate and its pending position. -/
theorem dispatch_search {p : BlockPlacement} {s : Cpu} {input out : ByteArray} {level : Nat}
    (g : Geometry p) (body : BodyState p s input out) (phase : SearchPhase p s level) (fit : level ≤ 6) :
    ∃ t n trace, Prefix p.code s t n trace ∧ n ≤ 16 * (p.length + 1) ∧
      BodyState p t input out ∧ t.regs.r13 = s.regs.r13 ∧ BodyFrame p s.mem t.mem 0 ∧ ScanDispatch p t level ∧ BodyTraceWithin p (2 * tableCapacity level) trace := by
  cases phase with
  | matched ready =>
    exact ⟨s, 0, [], .done s, by omega, body, rfl, ⟨fun _ _ _ => rfl⟩, .matched ready, DataTrace.empty _ _⟩
  | scanning pc inv =>
    have cap := (tableCapacity_bounds fit).2
    have code : TableCodeSeparate p.code s.regs.rsi (tableCapacity level) := by
      rw [body.registers.table]
      exact g.tableCode cap
    obtain ⟨t, n, trace, searched, cost, live, image, saved, frame, answer, scanData⟩ :=
      search_probe_loop body.image body.runtime pc fit inv code (g.canonicalCode _ (by decide)) (g.canonicalCode _ (by decide))
    have layout := probe_layout saved
    have pending : t.regs.r13 = s.regs.r13 := by
      change (probeSaved t.regs).r13 = (probeSaved s.regs).r13
      exact congrArg Regs.r13 saved
    rw [body.registers.table] at frame
    have tBody := table_preserves_body g body layout live image pending cap frame
    rw [body.registers.length] at cost
    refine ⟨t, n, trace, searched, by omega, tBody, pending, BodyFrame.table cap frame, ?_, body.registers.probe_trace_tight scanData⟩
    cases answer with
    | exhausted ready => exact .tail ready
    | found ready pendingBound precedes inside equal table =>
      have limit : t.regs.r12 = s.regs.r12 := by
        change (probeSaved t.regs).r12 = (probeSaved s.regs).r12
        exact congrArg Regs.r12 saved
      have cfg : t.regs.rcx = s.regs.rcx := by
        change (probeSaved t.regs).rcx = (probeSaved s.regs).rcx
        exact congrArg Regs.rcx saved
      refine .matched ⟨.literal ready (by rwa [pending]), ⟨precedes, ?_, ?_⟩, ?_, ?_, ?_⟩
      · rwa [layout.size]
      · rw [layout.source]
        exact equal
      · rwa [← body.registers.table]
      · rw [limit, inv.margin, body.registers.length]
      · rw [cfg]
        exact inv.shift

/-- Refresh the latest matched source word and return to the driver
with the same output and a checked direct match or search state. -/
theorem restart_body_search {p : BlockPlacement} {s : Cpu} {input out : ByteArray} {level : Nat}
    (g : Geometry p) (body : BodyState p s input out) (fit : level ≤ 6)
    (pc : s.rip = p.code + 488#64) (inv : RefreshState s level) :
    ∃ t n trace, Prefix p.code s t n trace ∧ n ≤ 23 ∧
      BodyState p t input out ∧ t.regs.r13 = s.regs.r13 ∧ BodyFrame p s.mem t.mem 0 ∧ SearchPhase p t level ∧ BodyTraceWithin p (2 * tableCapacity level) trace := by
  have cap := (tableCapacity_bounds fit).2
  have code : TableCodeSeparate p.code s.regs.rsi (tableCapacity level) := by
    rw [body.registers.table]
    exact g.tableCode cap
  have source : TableSourceSeparate s.regs.r8 s.regs.rsi s.regs.r9.toNat (tableCapacity level) := by
    rw [body.registers.source, body.registers.table, body.registers.length]
    exact g.tableSource cap
  obtain ⟨t, n, trace, retired, live, image, layout, saved, frame, answer, refreshData⟩ :=
    refresh_and_resume body.image pc body.runtime fit inv code source
      (g.canonicalCode _ (by decide)) (g.canonicalCode _ (by decide))
  have pending : t.regs.r13 = s.regs.r13 := by
    change (refreshSaved t.regs).r13 = (refreshSaved s.regs).r13
    exact congrArg Regs.r13 saved
  rw [body.registers.table] at frame
  have tBody := table_preserves_body g body layout live image pending cap frame
  cases answer with
  | matched ready position predecessor same inside table =>
    have limit : t.regs.r12 = s.regs.r12 := by
      change (refreshSaved t.regs).r12 = (refreshSaved s.regs).r12
      exact congrArg Regs.r12 saved
    have cfg : t.regs.rcx = s.regs.rcx := by
      change (refreshSaved t.regs).rcx = (refreshSaved s.regs).rcx
      exact congrArg Regs.rcx saved
    refine ⟨t, 14, trace, retired, by decide, tBody, pending, BodyFrame.table cap frame,
      .matched ⟨.adjacent ready (by rw [pending, inv.pending, position]), ⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩, body.registers.probe_trace_tight refreshData⟩
    · rwa [position]
    · rwa [layout.size]
    · rw [layout.source]
      exact same
    · rwa [position, ← body.registers.table]
    · rw [limit, inv.limit, body.registers.length]
    · rw [cfg]
      exact inv.shift
  | restart ready next _ =>
    exact ⟨t, 23, trace, retired, by decide, tBody, pending, BodyFrame.table cap frame, .scanning ready next, body.registers.probe_trace_tight refreshData⟩

end Snappy.CompressBlock.X86_64

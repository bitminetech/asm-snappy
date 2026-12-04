import SnappyProofs.Uncompress.X86_64ReadTransition
import SnappyProofs.ReadLength.X86_64Frame

namespace Snappy.Uncompress.X86_64

open X86
open Snappy.ReadLength.X86_64

private theorem expected_reader {s : CallState} (entry : callEntry s) :
    let t : CallState := ⟨s.call, s.grants, execute s.call.codeBase s.cpu⟩
    Snappy.ReadLength.X86_64.Path s.call.codeBase (expectedTrace s) s.cpu t.cpu ∧
      t.cpu.rip = s.cpu.mem.readSize .q s.call.stack.base := by
  have canonicalReturn : plausibleReturn s.cpu = true := by
    unfold plausibleReturn
    rw [entry.stackAddress]
    exact entry.returnCanonical
  have count : (s.cpu.mem.readSize .q (s.cpu.regs.rdi + 8#64)).toNat = s.call.bytes.length := by
    rw [entry.descriptorAddress]
    exact entry.count
  have bytes : ∀ j b, s.call.bytes[j]? = some b →
      s.cpu.mem.read (s.cpu.mem.readSize .q s.cpu.regs.rdi + BitVec.ofNat 64 j) = b.toBitVec := by
    rw [entry.descriptorAddress, entry.inputAddress]
    exact entry.bytes
  have stackApart : returnWordApart s.cpu.regs.rsp s.cpu.regs.rsi := by
    rw [entry.stackAddress, entry.outputAddress]
    exact separatedStack entry
  have codeApart : outputImageApart s.call.codeBase s.cpu.regs.rsi := by
    rw [entry.outputAddress]
    exact separatedImage entry
  have loops := canonicalOffset entry (offset := 15) (by decide)
  have group := canonicalOffset entry (offset := 38) (by decide)
  have success := canonicalOffset entry (offset := 63) (by decide)
  have corrupt := canonicalOffset entry (offset := 73) (by decide)
  have path := invocation_fetched s.call.codeBase s.cpu s.call.bytes entry.image entry.running entry.pc
    loops group success corrupt canonicalReturn count bytes codeApart stackApart
  rw [entry.descriptorAddress, entry.inputAddress, entry.outputAddress, entry.stackAddress] at path
  have returned := (execute_result s.call.codeBase s.cpu s.call.bytes entry.running entry.pc loops group success corrupt
    canonicalReturn count bytes stackApart).2.1
  rw [entry.stackAddress] at returned
  exact ⟨path, returned⟩

theorem reader_trace_exact {s t : CallState} {steps trace} (entry : callEntry s)
    (run : callRuns s t steps trace) : trace = expectedTrace s := by
  obtain ⟨path, returned⟩ := expected_reader entry
  have outside := callerOutside entry
  exact (run.2.2.2.2.2.unique path (fetch_outside (run.2.2.2.2.1.symm ▸ outside))
    (fetch_outside (returned.symm ▸ outside))).2

def ReaderLanes (s : CallState) (address : Val) : Prop :=
  (∃ i < 16, address = s.call.descriptor.base + BitVec.ofNat 64 i) ∨
  (∃ i < 5, i < s.call.bytes.length ∧ address = s.call.input.base + BitVec.ofNat 64 i) ∨
  (∃ i < 8, address = s.call.stack.base + BitVec.ofNat 64 i)

private theorem fetched_not_read (base : Val) (ranges : List (Nat × Nat)) (group : List Access)
    (listed : group ∈ pureEvents base ranges) (access : Access) (member : access ∈ group) :
    access.kind ≠ .read := by
  obtain ⟨pair, _, rfl⟩ := List.mem_map.mp listed
  rcases pair with ⟨offset, width⟩
  simp only [fetchEvent, List.mem_singleton] at member
  subst access
  change AccessKind.fetch ≠ AccessKind.read
  decide

set_option linter.unusedSimpArgs false in
private theorem group_read {base source : Val} {offset shift : Nat} {byte : Option UInt8}
    {line : List Access} {access : Access}
    (listed : line ∈ groupEvents base source offset shift byte) (member : access ∈ line)
    (read : access.kind = .read) :
    byte.isSome = true ∧ access = ⟨.read, source + BitVec.ofNat 64 offset, 1⟩ := by
  unfold groupEvents at listed
  rcases List.mem_append.mp listed with initial | following
  · exact False.elim (fetched_not_read _ _ _ initial _ member read)
  cases byte with
  | none => simp at following
  | some byte =>
    simp only [List.cons_append, List.nil_append, List.mem_cons] at following
    rcases following with rfl | following
    · simp only [fetchEvent, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl
      · cases read
      · exact ⟨rfl, rfl⟩
    · have n1 : line ∈ pureEvents base [(25, 3), (28, 3), (31, 2)] → access.kind ≠ .read :=
        fun h => fetched_not_read _ _ _ h _ member
      have n2 : line ∈ pureEvents base [(33, 3), (36, 2)] → access.kind ≠ .read :=
        fun h => fetched_not_read _ _ _ h _ member
      have n3 : line ∈ pureEvents base [(38, 3), (41, 4), (45, 3), (48, 3), (51, 5), (56, 2)] →
          access.kind ≠ .read := fun h => fetched_not_read _ _ _ h _ member
      have n4 : line ∈ pureEvents base [(58, 3), (61, 2)] → access.kind ≠ .read :=
        fun h => fetched_not_read _ _ _ h _ member
      exfalso
      repeat' split at following
      all_goals simp only [List.mem_append, List.not_mem_nil, or_false, false_or,
        List.nil_append, List.append_nil] at following
      all_goals grind

private theorem loop_read (base source : Val) (fuel offset : Nat) (bytes : List UInt8)
    {line : List Access} {access : Access} (listed : line ∈ loopEvents base source fuel offset bytes)
    (member : access ∈ line) (read : access.kind = .read) :
    ∃ i < offset + fuel, i < offset + bytes.length ∧ access = ⟨.read, source + BitVec.ofNat 64 i, 1⟩ := by
  induction fuel generalizing offset bytes with
  | zero => simp [loopEvents] at listed
  | succ fuel ih =>
    cases bytes with
    | nil =>
      have no := group_read listed member read
      cases no.1
    | cons byte rest =>
      unfold loopEvents at listed
      rcases List.mem_append.mp listed with now | later
      · exact ⟨offset, by omega, by simp, (group_read now member read).2⟩
      · split at later
        · simp at later
        · split at later
          · simp at later
          · obtain ⟨i, bounded, inside, same⟩ := ih (offset+1) rest later
            exact ⟨i, by omega, by simp only [List.length_cons]; omega, same⟩

set_option maxHeartbeats 1300000 in
set_option linter.unusedSimpArgs false in
theorem expected_read_lanes {s : CallState} {line : List Access} {access : Access}
    (listed : line ∈ expectedTrace s) (member : access ∈ line) (read : access.kind = .read)
    {lane : Nat} (within : lane < access.width) :
    ReaderLanes s (access.address + BitVec.ofNat 64 lane) := by
  unfold expectedTrace invocationEvents at listed
  simp only [List.mem_append] at listed
  rcases listed with (first | loop) | epilogue
  · simp [entryEvents, fetchEvent] at first
    rcases first with rfl | rfl | rfl | rfl | rfl
    all_goals simp only [fetchEvent, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at member
    all_goals
      first
      | rcases member with rfl | rfl
        · cases read
        · exact .inl ⟨lane, by change lane < 8 at within; omega, rfl⟩
      | rcases member with rfl | rfl
        · cases read
        · refine .inl ⟨8 + lane, by change lane < 8 at within; omega, ?_⟩
          rw [BitVec.ofNat_add, ← BitVec.add_assoc]
      | subst access; cases read
  · obtain ⟨i, finite, leading, rfl⟩ := loop_read _ _ 5 0 _ loop member read
    have zero : lane = 0 := by change lane < 1 at within; omega
    subst lane
    exact .inr (.inl ⟨i, finite, by simpa using leading, by simp⟩)
  · unfold epilogueEvents at epilogue
    split at epilogue
    · simp [returnEvent, fetchEvent] at epilogue
      rcases epilogue with rfl | rfl | rfl | rfl
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at member
        rcases member with rfl | rfl <;> cases read
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at member
        rcases member with rfl | rfl <;> cases read
      · simp only [List.mem_singleton] at member
        subst access
        cases read
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at member
        rcases member with rfl | rfl
        · cases read
        · exact .inr (.inr ⟨lane, within, rfl⟩)
    · simp [returnEvent, fetchEvent] at epilogue
      rcases epilogue with rfl | rfl
      · simp only [List.mem_singleton] at member
        subst access
        cases read
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at member
        rcases member with rfl | rfl
        · cases read
        · exact .inr (.inr ⟨lane, within, rfl⟩)

end Snappy.Uncompress.X86_64

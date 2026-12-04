import SnappyProofs.UncompressBlock.ARM64ControlEffect

namespace Snappy.UncompressBlock.ARM64

open Arm64

/-- Instrument a real local execution with its public data values. The extra
list contains the four Span words and the encoded tag, length and offset
words that actually reach the parser. Payload reads and stores add nothing. -/
inductive MetadataRun (base : Address) : Nat → List Access → List Address → State → State → Prop where
  | done (state : State) : MetadataRun base 0 [] [] state state
  | step {site : Nat} {current final : State} {instruction : Instr} {steps : Nat}
      {trace : List Access} {values : List Address}
      (inside : site < 95) (pc : current.pc = base + BitVec.ofNat 64 (4 * site))
      (decodedAt : decoded site = some instruction)
      (running : current.status = .Running)
      (fetched : (program base).fetchMem current.mem current.pc = some instruction)
      (remaining : MetadataRun base steps trace values ((program base).evalInst instruction current) final) :
      MetadataRun base (steps + 1) (instructionAccess current instruction ++ trace)
        (publicWords site current instruction ++ values) current final

theorem TracedSteps.metadata {base : Address} {start final : State} {count : Nat} {trace : List Access}
    (run : TracedSteps base count trace start final) :
    ∃ words, MetadataRun base count trace words start final := by
  induction run with
  | done => exact ⟨[], .done _⟩
  | step site running fetched _ ih =>
    obtain ⟨index, inside, pc, decodedAt⟩ := site
    obtain ⟨tail, remaining⟩ := ih
    exact ⟨_, .step inside pc decodedAt running fetched remaining⟩

theorem MetadataRun.traced {base : Address} {start final : State} {count : Nat}
    {trace : List Access} {words : List Address} (run : MetadataRun base count trace words start final) :
    TracedSteps base count trace start final := by
  induction run with
  | done => exact .done _
  | step inside pc decodedAt running fetched _ ih =>
    exact .step ⟨_, inside, pc, decodedAt⟩ running fetched ih

theorem MetadataRun.append {base : Address} {leftCount rightCount : Nat}
    {leftTrace rightTrace : List Access} {leftWords rightWords : List Address}
    {start middle final : State}
    (left : MetadataRun base leftCount leftTrace leftWords start middle)
    (right : MetadataRun base rightCount rightTrace rightWords middle final) :
    MetadataRun base (leftCount + rightCount) (leftTrace ++ rightTrace)
      (leftWords ++ rightWords) start final := by
  induction left with
  | done => simpa using right
  | @step site state _ instruction count trace words inside pc code running fetched tail ih =>
    rw [List.append_assoc, List.append_assoc, Nat.add_right_comm count 1 rightCount]
    exact .step inside pc code running fetched (ih right)

theorem MetadataRun.single {base : Address} {state : State} {index : Nat} {instruction : Instr}
    (inside : index < 95) (decodedAt : decoded index = some instruction)
    (running : state.status = .Running) (loaded : ImageLoaded base state.mem)
    (pc : state.pc = base + BitVec.ofNat 64 (4 * index)) :
    MetadataRun base 1 (instructionAccess state instruction) (publicWords index state instruction)
      state ((program base).evalInst instruction state) := by
  have fetched : (program base).fetchMem state.mem state.pc = some instruction := by
    rw [pc]
    exact (fetch_word loaded inside).trans decodedAt
  simpa only [List.append_nil] using
    (MetadataRun.step inside pc decodedAt running fetched (MetadataRun.done _))

def prefixWords (base : Address) (startIndex : Nat) (instructions : List Instr) (state : State) :
    Nat → List Address
  | 0 => []
  | count + 1 =>
    prefixWords base startIndex instructions state count ++
      publicWords (startIndex + count) (evaluatePrefix base instructions state count) instructions[count]!

theorem replay_fixed_metadata {base : Address} {startIndex : Nat} {instructions : List Instr}
    {initial : State} (count : Nat) (inside : count ≤ instructions.length)
    (decodeAt : ∀ index < instructions.length, decoded (startIndex + index) = some instructions[index]!)
    (imageExtent : startIndex + instructions.length ≤ 95)
    (atInstruction : ∀ index < count,
      let current := evaluatePrefix base instructions initial index
      current.status = .Running ∧ ImageLoaded base current.mem ∧
        current.pc = base + BitVec.ofNat 64 (4 * (startIndex + index))) :
    ∃ trace, MetadataRun base count trace (prefixWords base startIndex instructions initial count)
      initial (evaluatePrefix base instructions initial count) := by
  induction count with
  | zero => exact ⟨[], .done initial⟩
  | succ count ih =>
    have inBody : count < instructions.length := by omega
    obtain ⟨trace, path⟩ := ih (by omega) (fun index smaller => atInstruction index (by omega))
    obtain ⟨running, loaded, pc⟩ := atInstruction count (by omega)
    have stepped := MetadataRun.single (by omega : startIndex + count < 95)
      (decodeAt count inBody) running loaded pc
    have next : evaluatePrefix base instructions initial (count + 1) =
        (program base).evalInst instructions[count]! (evaluatePrefix base instructions initial count) := by
      unfold evaluatePrefix
      rw [List.take_succ_eq_append_getElem inBody, List.foldl_append]
      simp only [List.foldl_cons, List.foldl_nil, getElem!_pos instructions count inBody]
    rw [← next] at stepped
    exact ⟨trace ++ _, path.append stepped⟩

end Snappy.UncompressBlock.ARM64

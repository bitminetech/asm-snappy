import SnappyProofs.GetUncompressedLength.ARM64Invocation
import SnappyProofs.GetUncompressedLength.Reference
import SnappyProofs.ReadLength.ARM64Canonical

namespace Snappy.GetUncompressedLength.ARM64

open Arm64
open Snappy.ReadLength.ARM64 (CallState Region callABI callReference callRuns callerFrame)
open SnappyProofs.ARM64Memory

def readerStores (start : Invocation) : List (Nat × Addr) :=
  match SnappyReference.readLength start.place.bytes with
  | none => []
  | some (length, used) => [(112, BitVec.ofNat 64 length), (120, BitVec.ofNat 64 used)]

theorem reader_return_memory {start : Invocation} {finish : CallState}
    (entry : Entry start) (reference : callReference (beforeCall start) finish) :
    finish.cpu.mem = storeStack (stackBase start.cpu) start.cpu.mem (beforeCallStores start ++ readerStores start) := by
  have place : start.place.stack.base = stackBase start.cpu := congrArg Region.base entry.stackPlacement
  unfold callReference at reference
  change (match SnappyReference.readLength start.place.bytes with
    | none => _
    | some (length, used) => finish.cpu.readReg64 .x0 = 0#64 ∧
        finish.cpu.mem = ((beforeCall start).cpu.mem.write64 ((localLength start).base) (BitVec.ofNat 64 length)).write64
          ((localLength start).base + 8#64) (BitVec.ofNat 64 used)) at reference
  cases decoded : SnappyReference.readLength start.place.bytes with
  | none =>
    rw [decoded] at reference
    simpa only [readerStores, decoded, List.append_nil, beforeCall_memory entry] using reference.2
  | some result =>
    obtain ⟨length, consumed⟩ := result
    rw [decoded] at reference
    rw [reference.2, beforeCall_memory entry]
    simp [readerStores, decoded, storeStack, List.foldl_append, localLength, place, BitVec.add_assoc]

theorem reader_keeps_frame {start : Invocation} {finish : CallState}
    (entry : Entry start) (abi : callABI (beforeCall start) finish) :
    finish.cpu.sp = start.place.stack.base ∧ finish.cpu.readReg64 .x19 = start.place.output.base := by
  have sp := congrArg State.sp abi.1
  have arg := congrArg (fun s : State => s.readReg64 .x19) abi.1
  have frame : start.place.stack.base = stackBase start.cpu := congrArg Region.base entry.stackPlacement
  obtain ⟨_, _, captured, _, stack, _⟩ := called_reader_registers start.place.code (prelude start.cpu)
  have ⟨readySP, _, _, _, output⟩ := prelude_placement start.cpu
  refine ⟨?_, ?_⟩
  · exact sp.trans (stack.trans (readySP.trans frame.symm))
  · have same : finish.cpu.readReg64 .x19 = (beforeCall start).cpu.readReg64 .x19 := by
      simpa [callerFrame, State.readReg64, RegFile.read] using arg
    exact same.trans (captured.trans (output.trans entry.outputArg))

private theorem returnStore_bounded (start : Invocation) {row : Nat × Addr}
    (whereWritten : row ∈ beforeCallStores start ++ readerStores start) : row.1 + 8 ≤ 128 := by
  rcases List.mem_append.mp whereWritten with before | after
  · exact beforeStores_bounded start before
  · unfold readerStores at after
    split at after
    · cases after
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at after
      rcases after with rfl | rfl <;> simp

theorem reader_return_image {start : Invocation} {finish : CallState}
    (entry : Entry start) (reference : callReference (beforeCall start) finish) :
    HasImage start.place.code finish.cpu.mem := by
  rw [reader_return_memory entry reference]
  intro index
  obtain ⟨alignment, executable, word⟩ := entry.wrapperImage index
  refine ⟨alignment, ?_, ?_⟩
  · rw [storeStack_canExec]
    exact executable
  · rw [← word]
    apply read32_eq_of_cells
    intro i hi
    apply stored_stack_cells_outside
    intro row member j hj
    have separate := stackAwayFromWrapper entry
    rw [congrArg Snappy.ReadLength.ARM64.Region.base entry.stackPlacement] at separate
    rw [BitVec.add_assoc (stackBase start.cpu), ← BitVec.ofNat_add]
    exact separate index i hi (row.1 + j) (by have := returnStore_bounded start member; omega)

theorem reader_outside_stack {start : Invocation} {finish : CallState}
    (entry : Entry start) (reference : callReference (beforeCall start) finish)
    {address : Addr} (outside : ¬start.place.stack.contains ⟨address, 1⟩) :
    finish.cpu.mem.cells address = start.cpu.mem.cells address := by
  rw [reader_return_memory entry reference]
  apply stored_stack_cells_outside
  intro row member i hi same
  have written := returnStore_bounded start member
  have size := stackRoom_size entry
  have frame : start.place.stack.base = stackBase start.cpu := congrArg Snappy.ReadLength.ARM64.Region.base entry.stackPlacement
  have inside := Snappy.ReadLength.ARM64.containsOffset (stackRoom entry)
    (i := row.1 + i) (width := 1) (by omega) (by decide)
  rw [same, BitVec.add_assoc (stackBase start.cpu), ← BitVec.ofNat_add] at outside
  exact outside (frame ▸ inside)

private theorem beforeCall_saved {start : Invocation} (entry : Entry start) :
    StackSaved start.cpu (beforeCall start).cpu.mem := by
  have saved := prelude_saved start.cpu
  rw [prelude_stack_stores] at saved
  rw [beforeCall_memory entry, beforeCallStores, storeStack_append]
  have low := saved.writeLocal 96 (by decide) (by decide) (by decide) start.place.payload.base
  exact low.writeLocal 104 (by decide) (by decide) (by decide) _

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem reader_saved {start : Invocation} {finish : CallState}
    (entry : Entry start) (reference : callReference (beforeCall start) finish) :
    StackSaved start.cpu finish.cpu.mem := by
  have saved := beforeCall_saved entry
  rw [beforeCall_memory entry] at saved
  rw [reader_return_memory entry reference, storeStack_append]
  cases decoded : SnappyReference.readLength start.place.bytes with
  | none => simpa only [readerStores, decoded, storeStack, List.foldl_nil] using saved
  | some result =>
    obtain ⟨length, used⟩ := result
    rw [readerStores, decoded]
    have low := saved.writeLocal 112 (by decide) (by decide) (by decide) (BitVec.ofNat 64 length)
    exact low.writeLocal 120 (by decide) (by decide) (by decide) (BitVec.ofNat 64 used)

def resultBranch (base : Addr) (s : State) : State :=
  s.setPC (base + if s.readReg64 .x0 = 0 then 64#64 else 72#64)

def publishIfSuccessful (base : Addr) (s : State) : State :=
  let selected := resultBranch base s
  if s.readReg64 .x0 = 0 then publishLength (loadLocalLength selected) else selected

def resultPublic (s : State) : List PublicRow :=
  publicSchedule (if s.readReg64 .x0 = 0 then [15, 16, 17] else [15]) s.sp 0 (s.readReg64 .x19)

theorem publishIfSuccessful_fields (base : Addr) (s : State) :
    (publishIfSuccessful base s).sp = s.sp ∧
    (publishIfSuccessful base s).status = s.status ∧
    (publishIfSuccessful base s).readReg64 .x0 = s.readReg64 .x0 ∧
    (publishIfSuccessful base s).pc = base + 72#64 := by
  by_cases ok : s.readReg64 .x0 = 0
  · simp only [publishIfSuccessful, resultBranch, ok, ite_true]
    simp [State.setPC, publishLength, loadLocalLength, State.advancePC, State.readReg64,
      State.writeReg64, RegFile.read, RegFile.write, BitVec.add_assoc]
    exact ok
  · simp only [publishIfSuccessful, resultBranch, ite_eq_right ok]
    exact ⟨rfl, rfl, rfl, rfl⟩

theorem publishIfSuccessful_memory (base : Addr) (s : State) :
    (publishIfSuccessful base s).mem = if s.readReg64 .x0 = 0 then
      s.mem.write64 (s.readReg64 .x19) (s.mem.read64 (s.sp + 112#64)) else s.mem := by
  unfold publishIfSuccessful
  split <;> simp [resultBranch, publishLength, loadLocalLength, State.advancePC, State.setPC,
    State.readReg64, State.writeReg64, RegFile.read, RegFile.write]

private theorem publish_saved {start : Invocation} {reader : CallState} (entry : Entry start)
    (reference : callReference (beforeCall start) reader) (abi : callABI (beforeCall start) reader) :
    StackSaved start.cpu (publishIfSuccessful start.place.code reader.cpu).mem := by
  have saved := reader_saved entry reference
  rw [publishIfSuccessful_memory]
  split
  · obtain ⟨_, resultPtr⟩ := reader_keeps_frame entry abi
    rw [resultPtr]
    apply saved.writeOutput
    intro offset hi i hj
    have validOutput := entry.valid start.place.output (by simp)
    have apart := entry.stackSeparate start.place.output (by simp)
    have size := entry.outputSize
    have frame : start.place.stack.base = stackBase start.cpu :=
      congrArg Snappy.ReadLength.ARM64.Region.base entry.stackPlacement
    rw [← frame]
    exact disjointOffsets (stackRoom entry) validOutput apart
      (by rw [stackRoom_size entry]; omega) (by omega)
  · exact saved

def returnedInvocation (start : Invocation) (reader : CallState) : Invocation :=
  ⟨start.place, epilogue (publishIfSuccessful start.place.code reader.cpu)⟩

theorem returned_abi {start : Invocation} {reader : CallState} (entry : Entry start)
    (reference : callReference (beforeCall start) reader) (abi : callABI (beforeCall start) reader) :
    ABI start (returnedInvocation start reader) := by
  let body := publishIfSuccessful start.place.code reader.cpu
  have saved := publish_saved entry reference abi
  have stack := (reader_keeps_frame entry abi).1
  have loc : start.place.stack.base = stackBase start.cpu :=
    congrArg Snappy.ReadLength.ARM64.Region.base entry.stackPlacement
  have frame : body.sp = stackBase start.cpu :=
    (publishIfSuccessful_fields start.place.code reader.cpu).1.trans (stack.trans loc)
  refine ⟨epilogue_link frame saved, epilogue_stack frame, epilogue_registers frame saved, ?_⟩
  have same := congrArg State.vregs abi.1
  change reader.cpu.vregs = start.cpu.vregs at same
  change (epilogue body).vregs = start.cpu.vregs
  change body.vregs = start.cpu.vregs
  unfold body publishIfSuccessful
  split <;> exact same

theorem returned_effects {start : Invocation} {reader : CallState}
    (abi : callABI (beforeCall start) reader) : Effects start (returnedInvocation start reader) := by
  let body := publishIfSuccessful start.place.code reader.cpu
  have fs := congrArg State.fs abi.1
  have trace := congrArg State.trace abi.1
  have index := congrArg State.oracleIdx abi.1
  change reader.cpu.fs = start.cpu.fs at fs
  change reader.cpu.trace = start.cpu.trace at trace
  change reader.cpu.oracleIdx = start.cpu.oracleIdx at index
  obtain ⟨_, _, _, traceReturn, fsReturn, indexReturn⟩ := epilogue_unchanged_fields body
  change (epilogue body).fs = start.cpu.fs ∧ (epilogue body).trace = start.cpu.trace ∧
    (epilogue body).oracleIdx = start.cpu.oracleIdx
  rw [traceReturn, fsReturn, indexReturn]
  unfold body publishIfSuccessful
  split <;> exact ⟨fs, trace, index⟩

private theorem reader_length_slot {start : Invocation} {reader : CallState} {len used : Nat}
    (entry : Entry start) (reference : callReference (beforeCall start) reader)
    (abi : callABI (beforeCall start) reader) (good : SnappyReference.readLength start.place.bytes = some (len, used)) :
    reader.cpu.mem.read64 (reader.cpu.sp + 112#64) = BitVec.ofNat 64 len := by
  let base := stackBase start.cpu
  let old := storeStack base start.cpu.mem (beforeCallStores start)
  let low := old.write64 (base + 112#64) (BitVec.ofNat 64 len)
  have stack := (reader_keeps_frame entry abi).1
  have place : start.place.stack.base = base := congrArg Snappy.ReadLength.ARM64.Region.base entry.stackPlacement
  rw [reader_return_memory entry reference, readerStores, good, stack, place, storeStack_append]
  change (low.write64 (base + 120#64) (BitVec.ofNat 64 used)).read64 (base + 112#64) = _
  have load := write64_read64_slot low base (BitVec.ofNat 64 used) 112 120 (by decide) (by decide) (by decide) (by decide)
  rw [ite_eq_right (by decide : 112 ≠ 120)] at load
  exact load.trans (write64_read64_same old _ _)

theorem returned_cells_outside {start : Invocation} {reader : CallState} (entry : Entry start)
    (reference : callReference (beforeCall start) reader) (abi : callABI (beforeCall start) reader)
    {address : Addr} (outStack : ¬start.place.stack.contains ⟨address, 1⟩)
    (outResult : ¬start.place.output.contains ⟨address, 1⟩) :
    (returnedInvocation start reader).cpu.mem.cells address = start.cpu.mem.cells address := by
  have mem := (epilogue_unchanged_fields (publishIfSuccessful start.place.code reader.cpu)).1
  change (epilogue (publishIfSuccessful start.place.code reader.cpu)).mem.cells address = _
  rw [mem, publishIfSuccessful_memory]
  have frame := reader_outside_stack entry reference outStack
  split
  · have destination := (reader_keeps_frame entry abi).2
    rw [destination, write64_cells_outside]
    · exact frame
    · intro j small same
      apply outResult
      rw [same]
      exact Snappy.ReadLength.ARM64.containsOffset (entry.valid start.place.output (by simp))
        (by have := entry.outputSize; omega) (by decide)
  · exact frame

private theorem reference_bridge (start : Invocation) :
    (SnappyReference.getUncompressedLength ⟨start.place.bytes.toArray⟩).toOption =
      (SnappyReference.readLength start.place.bytes).map Prod.fst := by
  simpa [EthLib.Base.toList_eq_data_toList] using
    (Snappy.GetUncompressedLength.reference_length ⟨start.place.bytes.toArray⟩)

private theorem result_outside_stack {start : Invocation} (entry : Entry start) {address : Addr}
    (inside : start.place.output.contains ⟨address, 1⟩) : ¬start.place.stack.contains ⟨address, 1⟩ := by
  intro overlap
  have disjoint := entry.stackSeparate start.place.output (by simp)
  change start.place.output.base.toNat ≤ address.toNat ∧
    address.toNat + 1 ≤ start.place.output.base.toNat + start.place.output.size at inside
  change start.place.stack.base.toNat ≤ address.toNat ∧
    address.toNat + 1 ≤ start.place.stack.base.toNat + start.place.stack.size at overlap
  unfold Snappy.ReadLength.ARM64.Region.disjoint at disjoint
  omega

theorem referencePost_readLength (start finish : Invocation) :
    ReferencePost start finish ↔
      match (SnappyReference.readLength start.place.bytes).map Prod.fst with
      | some n => finish.cpu.readReg64 .x0 = 0#64 ∧
          finish.cpu.mem.read64 start.place.output.base = BitVec.ofNat 64 n
      | none => finish.cpu.readReg64 .x0 = 2#64 ∧
          ∀ address, start.place.output.contains ⟨address, 1⟩ →
            finish.cpu.mem.cells address = start.cpu.mem.cells address := by
  rw [← reference_bridge start]
  unfold ReferencePost
  cases SnappyReference.getUncompressedLength ⟨start.place.bytes.toArray⟩ <;> rfl

theorem returned_status {start : Invocation} {reader : CallState}
    (reference : callReference (beforeCall start) reader) :
    reader.cpu.readReg64 .x0 = if (SnappyReference.readLength start.place.bytes).isSome then 0#64 else 2#64 := by
  cases decoded : SnappyReference.readLength start.place.bytes with
  | none =>
    have result := reference
    simp [callReference, beforeCall, readerPlacement, decoded] at result
    exact result.1
  | some result =>
    obtain ⟨n, used⟩ := result
    have status := reference
    simp [callReference, beforeCall, readerPlacement, decoded] at status
    exact status.1

set_option maxRecDepth 8192 in
theorem returned_reference {start : Invocation} {reader : CallState} (entry : Entry start)
    (reference : callReference (beforeCall start) reader) (abi : callABI (beforeCall start) reader) :
    ReferencePost start (returnedInvocation start reader) := by
  rw [referencePost_readLength]
  let body := publishIfSuccessful start.place.code reader.cpu
  have ⟨memory, _, status, _, _, _⟩ := epilogue_unchanged_fields body
  have field := (publishIfSuccessful_fields start.place.code reader.cpu).2.2.1
  have preserved : (returnedInvocation start reader).cpu.readReg64 .x0 = reader.cpu.readReg64 .x0 :=
    status.trans field
  cases decoded : SnappyReference.readLength start.place.bytes with
  | none =>
    have corrupt : reader.cpu.readReg64 .x0 = 2#64 := by
      simp [returned_status reference, decoded]
    change (returnedInvocation start reader).cpu.readReg64 .x0 = 2#64 ∧ _
    refine ⟨preserved.trans corrupt, ?_⟩
    intro address within
    change (epilogue body).mem.cells address = start.cpu.mem.cells address
    have rejected : reader.cpu.readReg64 .x0 ≠ 0 := by rw [corrupt]; decide
    rw [memory, publishIfSuccessful_memory, ite_eq_right rejected]
    exact reader_outside_stack entry reference (result_outside_stack entry within)
  | some result =>
    obtain ⟨length, used⟩ := result
    have ok : reader.cpu.readReg64 .x0 = 0#64 := by
      simp [returned_status reference, decoded]
    change (returnedInvocation start reader).cpu.readReg64 .x0 = 0#64 ∧ _
    refine ⟨preserved.trans ok, ?_⟩
    change (epilogue body).mem.read64 start.place.output.base = BitVec.ofNat 64 length
    have succeeds : reader.cpu.readReg64 .x0 = (0 : Addr) := ok
    rw [memory, publishIfSuccessful_memory, ite_eq_left succeeds, (reader_keeps_frame entry abi).2,
      reader_length_slot entry reference abi decoded, write64_read64_same]

set_option maxRecDepth 8192 in
theorem replay_result {base : Addr} {s : State} (loaded : HasImage base s.mem)
    (running : s.status = .Running) (pc : s.pc = base + 60#64)
    (aligned : s.spAligned = true) (stackReadable : StackReadable s.mem s.sp)
    (writable : s.mem.canWrite (s.readReg64 .x19) 8 = true)
    (separate : ∀ index : Fin Image.arm64Words.length, ∀ i < 4, ∀ j < 8,
      base + BitVec.ofNat 64 (4 * index.val) + BitVec.ofNat 64 i ≠
        s.readReg64 .x19 + BitVec.ofNat 64 j) :
    ∃ rows, WrapperSteps base rows s (publishIfSuccessful base s) ∧ rows.length ≤ 3 ∧
      rows.map projectRow = resultPublic s ∧
      HasImage base (publishIfSuccessful base s).mem := by
  have choose : Step (program base) s (resultBranch base s) := dispatch loaded running pc
  have observed : WrapperSteps base [(⟨15, by decide⟩, s)] s (resultBranch base s) := .step _ pc choose (.done _)
  by_cases ok : s.readReg64 .x0 = 0
  · have starts : (resultBranch base s).pc = base + 64#64 := by simp [resultBranch, ok, State.setPC]
    have push := publish_steps (initial := resultBranch base s) loaded running starts
      aligned (stackReadable 112 (by decide)) writable
    have image : HasImage base (publishIfSuccessful base s).mem := by
      rw [publishIfSuccessful_memory, ite_eq_left ok]
      exact preserves_image loaded separate
    refine ⟨[(⟨15, by decide⟩, s), (⟨16, by decide⟩, resultBranch base s),
      (⟨17, by decide⟩, loadLocalLength (resultBranch base s))], ?_, ?_, ?_, image⟩
    · simpa only [publishIfSuccessful, ok, ite_true, List.cons_append, List.nil_append] using observed.append push
    · simp
    · rw [resultPublic, ite_eq_left ok]
      rfl
  · have image : HasImage base (publishIfSuccessful base s).mem := by
      rw [publishIfSuccessful_memory, ite_eq_right ok]
      exact loaded
    refine ⟨[(⟨15, by decide⟩, s)], ?_, by simp, ?_, image⟩
    · simpa only [publishIfSuccessful, ite_eq_right ok] using observed
    · rw [resultPublic, ite_eq_right ok]
      rfl

theorem published_stack_readable (base : Addr) {s : State} (grant : StackReadable s.mem s.sp) :
    StackReadable (publishIfSuccessful base s).mem (publishIfSuccessful base s).sp := by
  intro offset within
  rw [publishIfSuccessful_memory, (publishIfSuccessful_fields base s).1]
  split
  · exact write64_keeps_readable _ _ _ _ _ (grant offset within)
  · exact grant offset within

theorem replay_return_body {base : Addr} {s : State} (loaded : HasImage base s.mem)
    (running : s.status = .Running) (pc : s.pc = base + 60#64)
    (aligned : s.spAligned = true) (stackReadable : StackReadable s.mem s.sp)
    (writable : s.mem.canWrite (s.readReg64 .x19) 8 = true)
    (separate : ∀ index : Fin Image.arm64Words.length, ∀ i < 4, ∀ j < 8,
      base + BitVec.ofNat 64 (4 * index.val) + BitVec.ofNat 64 i ≠
        s.readReg64 .x19 + BitVec.ofNat 64 j) :
    ∃ rows, WrapperSteps base rows s (epilogue (publishIfSuccessful base s)) ∧ rows.length ≤ 10 ∧
      rows.map projectRow = resultPublic s ++ epiloguePublic s.sp := by
  obtain ⟨_, selected, short, selectedShape, finalImage⟩ := replay_result loaded running pc aligned stackReadable writable separate
  obtain ⟨sp, active, _, returnedPC⟩ := publishIfSuccessful_fields base s
  have noFault : (publishIfSuccessful base s).status = .Running := active.trans running
  have stillAligned : (publishIfSuccessful base s).spAligned = true := by
    unfold State.spAligned at aligned ⊢
    rwa [sp]
  obtain ⟨_, rest, size, returnShape⟩ := replay_epilogue finalImage noFault returnedPC stillAligned
    (published_stack_readable base stackReadable)
  refine ⟨_, selected.append rest, by simp only [List.length_append, size]; omega, ?_⟩
  rw [List.map_append, selectedShape, returnShape, sp]

private theorem return_output_separate (start : Invocation) (entry : Entry start)
    (index : Fin Image.arm64Words.length) (i : Nat) (hi : i < 4) (j : Nat) (hj : j < 8) :
    start.place.code + BitVec.ofNat 64 (4 * index.val) + BitVec.ofNat 64 i ≠
      start.place.output.base + BitVec.ofNat 64 j := by
  have validCode := entry.valid start.place.wrapperCode (by simp)
  have validOutput := entry.valid start.place.output (by simp)
  have apart := entry.outputSeparate start.place.wrapperCode (by simp)
  have indexBound : index.val < 25 := index.isLt
  have size := entry.outputSize
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact Ne.symm (disjointOffsets validOutput validCode apart (by omega)
    (by change 4 * index.val + i < 100; omega))

private theorem reader_stack_readable {start : Invocation} {finish : CallState}
    (entry : Entry start) (reference : callReference (beforeCall start) finish)
    (stack : finish.cpu.sp = start.place.stack.base) : StackReadable finish.cpu.mem finish.cpu.sp := by
  intro addr within
  rw [reader_return_memory entry reference, stack]
  exact storeStack_stillReadable _ _ _ _ _ (entry.stackReadable addr within)

def invocationTail (start : Invocation) : List PublicRow :=
  publicSchedule (if (SnappyReference.readLength start.place.bytes).isSome then [15, 16, 17] else [15])
    (stackBase start.cpu) 0 start.place.output.base ++ epiloguePublic (stackBase start.cpu)

private theorem reader_tail {start : Invocation} {mid : CallState} {trace : List Snappy.ReadLength.ARM64.Event}
    {steps : Nat} (entry : Entry start) (actual : callRuns (beforeCall start) mid steps trace)
    (reference : callReference (beforeCall start) mid) (abi : callABI (beforeCall start) mid) :
    ∃ rows, WrapperSteps start.place.code rows mid.cpu (epilogue (publishIfSuccessful start.place.code mid.cpu)) ∧
      rows.length ≤ 10 ∧ rows.map projectRow = invocationTail start := by
  obtain ⟨stack, output⟩ := reader_keeps_frame entry abi
  have savedFrame : start.place.stack.base = stackBase start.cpu := congrArg Snappy.ReadLength.ARM64.Region.base entry.stackPlacement
  have aligned : mid.cpu.spAligned = true := by
    rw [State.spAligned, stack, savedFrame]
    simp [mask_aligned _ (stackBase_aligned entry)]
  have wrote : mid.cpu.mem.canWrite (mid.cpu.readReg64 .x19) 8 = true := by
    rw [output, reader_return_memory entry reference, storeStack_canWrite]
    exact entry.outputWritable
  have apart := return_output_separate start entry
  rw [← output] at apart
  have ⟨_, _, link, _⟩ := reader_arguments_agree entry
  have pc := actual.2.2.2.1.trans link
  obtain ⟨rows, path, size, shape⟩ := replay_return_body (reader_return_image entry reference)
    actual.2.2.1 pc aligned (reader_stack_readable entry reference stack) wrote apart
  refine ⟨rows, path, size, ?_⟩
  rw [shape]
  simp only [resultPublic, invocationTail, stack, savedFrame, output, returned_status reference]
  cases SnappyReference.readLength start.place.bytes <;> rfl

def invocationTrace (start : Invocation) : List Snappy.ReadLength.ARM64.Event :=
  (invocationPrefix start).map (observedProjection start.place.code) ++
  Snappy.ReadLength.ARM64.expectedTrace (beforeCall start) ++
  (invocationTail start).map (observedProjection start.place.code)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem replay_invocation (verified : SnappyProofs.Equal Snappy.ReadLength.ARM64.contract)
    {start : Invocation} (entry : Entry start) :
    ∃ readerFinal : CallState,
      TracePath start.place.code (invocationTrace start) start.cpu
        (epilogue (publishIfSuccessful start.place.code readerFinal.cpu)) ∧
      (invocationTrace start).length ≤ 107 ∧ readerFinal.cpu.status = .Running ∧
        callReference (beforeCall start) readerFinal ∧ callABI (beforeCall start) readerFinal := by
  obtain ⟨_, headPath, preBound, headShape, _⟩ := reaches_reader entry
  have localEntry := establishes_reader_entry entry
  have placement : (beforeCall start).call.codeBase = start.place.code + readerDelta := rfl
  obtain ⟨mid, count, inner, _, actual, steps, reference, abi⟩ := run_local_reader verified placement localEntry
  obtain ⟨_, standard, _⟩ := Snappy.ReadLength.ARM64.callWitness localEntry
  have same : Snappy.ReadLength.ARM64.publicEq (beforeCall start) (beforeCall start) := by
    simp [Snappy.ReadLength.ARM64.publicEq]
  obtain ⟨_, middleShape⟩ := verified.publicTrace localEntry localEntry same actual standard
  have readerPath := actual.2.2.2.2
  rw [placement] at readerPath
  have innerPath := embed_reader readerPath
  obtain ⟨_, tail, postBound, tailShape⟩ := reader_tail entry actual reference abi
  refine ⟨mid, ?_, ?_, actual.2.2.1, reference, abi⟩
  · rw [middleShape] at innerPath
    exact ((headPath.projected headShape).append innerPath).append (tail.projected tailShape)
  · simp only [invocationTrace, ← headShape, ← middleShape, ← tailShape, List.length_append,
      List.length_map, preBound, actual.2.1]
    omega

theorem replay_completed (verified : SnappyProofs.Equal Snappy.ReadLength.ARM64.contract)
    {start : Invocation} (entry : Entry start) :
    ∃ finish, Runs start finish (invocationTrace start).length (invocationTrace start) ∧
      (invocationTrace start).length ≤ 107 ∧ ReferencePost start finish ∧
      ABI start finish ∧ Effects start finish ∧
      (∀ event ∈ invocationTrace start, start.place.wrapperCode.contains ⟨event.pc, 4⟩ ∨
        start.place.readerCode.contains ⟨event.pc, 4⟩) ∧
      ∀ address, ¬start.place.stack.contains ⟨address, 1⟩ → ¬start.place.output.contains ⟨address, 1⟩ →
        finish.cpu.mem.cells address = start.cpu.mem.cells address := by
  obtain ⟨body, path, limit, active, reference, abi⟩ := replay_invocation verified entry
  let trace := invocationTrace start
  let finish := returnedInvocation start body
  have caller := returned_abi entry reference abi
  have bodyRunning := (publishIfSuccessful_fields start.place.code body.cpu).2.1.trans active
  have running : finish.cpu.status = .Running :=
    (epilogue_unchanged_fields (publishIfSuccessful start.place.code body.cpu)).2.1.trans bodyRunning
  have early : ∀ event ∈ trace, event.pc ≠ start.cpu.readReg64 .lr := by
    intro event member
    obtain ⟨site, state, seen⟩ := path.eventSite member
    rw [seen, site.pc_independent start.place.code state start.cpu]
    exact entry.returnOutside site
  refine ⟨finish, ⟨rfl, rfl, running, path.completed caller.1 early⟩, limit,
    returned_reference entry reference abi, caller, returned_effects abi, ?_, ?_⟩
  · intro event member
    obtain ⟨site, state, rfl⟩ := path.eventSite member
    cases site with
    | wrapper index =>
      have bound : index.val < 25 := index.isLt
      exact Or.inl (Snappy.ReadLength.ARM64.containsOffset (entry.valid start.place.wrapperCode (by simp))
        (i := 4 * index.val) (width := 4) (by change 4 * index.val + 4 ≤ 100; omega) (by decide))
    | reader index =>
      have bound : index.val < 24 := index.isLt
      exact Or.inr (Snappy.ReadLength.ARM64.containsOffset (entry.valid start.place.readerCode (by simp))
        (i := 4 * index.val) (width := 4) (by change 4 * index.val + 4 ≤ 96; omega) (by decide))
  · intro address stack output
    exact returned_cells_outside entry reference abi stack output

end Snappy.GetUncompressedLength.ARM64

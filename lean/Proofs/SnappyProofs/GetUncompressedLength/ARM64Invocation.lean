import SnappyProofs.GetUncompressedLength.ARM64Expected
import SnappyProofs.ReadLength.ARM64Footprint

namespace Snappy.GetUncompressedLength.ARM64

open Arm64
open Snappy.ReadLength.ARM64 (Access Event Region containsOffset)
open SnappyProofs.ARM64Memory

private theorem offsetNat {region : Region} (valid : region.valid) {i : Nat} (within : i < region.size) :
    (region.base + BitVec.ofNat 64 i).toNat = region.base.toNat + i := by
  unfold Region.valid at valid
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega : i < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]

theorem disjointOffsets {left right : Region} (validLeft : left.valid) (validRight : right.valid)
    (apart : left.disjoint right) {i j : Nat} (withinLeft : i < left.size) (withinRight : j < right.size) :
    left.base + BitVec.ofNat 64 i ≠ right.base + BitVec.ofNat 64 j := by
  intro eq
  have same := congrArg BitVec.toNat eq
  rw [offsetNat validLeft withinLeft, offsetNat validRight withinRight] at same
  unfold Region.disjoint at apart
  omega

def localSpan (start : Invocation) : Region := ⟨start.place.stack.base + 96#64, 16⟩
def localLength (start : Invocation) : Region := ⟨start.place.stack.base + 112#64, 16⟩

def readerPlacement (start : Invocation) : Snappy.ReadLength.ARM64.Placement :=
  ⟨start.place.readerCode.base, localSpan start, start.place.payload, localLength start, start.place.bytes⟩

def beforeCall (start : Invocation) : Snappy.ReadLength.ARM64.CallState :=
  ⟨readerPlacement start, calledReader start.place.code (prelude start.cpu)⟩

theorem stackRoom {start : Invocation} (entry : Entry start) : start.place.stack.valid :=
  entry.valid _ (by simp)

theorem stackRoom_size {start : Invocation} (entry : Entry start) : start.place.stack.size = 128 := by
  rw [entry.stackPlacement]

theorem mask_aligned (ptr : Addr) (aligned : ptr.toNat % 16 = 0) : ptr &&& 15#64 = 0#64 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and]
  change ptr.toNat &&& (2 ^ 4 - 1) = 0
  rw [Nat.and_two_pow_sub_one_eq_mod]
  exact aligned

theorem stackBase_aligned {start : Invocation} (entry : Entry start) :
    (stackBase start.cpu).toNat % 16 = 0 := by
  have below : (128#64 : Addr) ≤ start.cpu.sp := entry.stackLowerBound
  rw [stackBase, BitVec.toNat_sub_of_le below]
  have multiple := entry.stackAlign
  change (start.cpu.sp.toNat - 128) % 16 = 0
  omega

private theorem stackRoom_contains {start : Invocation} (entry : Entry start) {i width : Nat}
    (room : i + width ≤ 128) (positive : 0 < width) :
    start.place.stack.contains ⟨start.place.stack.base + BitVec.ofNat 64 i, width⟩ := by
  apply containsOffset (stackRoom entry) _ positive
  rwa [stackRoom_size entry]

private theorem subregion_valid {parent child : Region} (outer : parent.valid)
    (inside : parent.contains ⟨child.base, child.size⟩) : child.valid := by
  unfold Region.valid at outer ⊢
  change parent.base.toNat ≤ child.base.toNat ∧ child.base.toNat + child.size ≤ parent.base.toNat + parent.size at inside
  omega

private theorem subregion_disjoint {parent child other : Region}
    (inside : parent.contains ⟨child.base, child.size⟩) (apart : parent.disjoint other) :
    child.disjoint other := by
  change parent.base.toNat ≤ child.base.toNat ∧ child.base.toNat + child.size ≤ parent.base.toNat + parent.size at inside
  unfold Region.disjoint at apart ⊢
  omega

theorem span_in_stack {start : Invocation} (entry : Entry start) :
    start.place.stack.contains ⟨(localSpan start).base, (localSpan start).size⟩ :=
  stackRoom_contains entry (i := 96) (width := 16) (by decide) (by decide)

theorem length_in_stack {start : Invocation} (entry : Entry start) :
    start.place.stack.contains ⟨(localLength start).base, (localLength start).size⟩ :=
  stackRoom_contains entry (i := 112) (width := 16) (by decide) (by decide)

theorem stackAwayFromWrapper {start : Invocation} (entry : Entry start) :
    StackDisjointFromImage start.place.code start.place.stack.base := by
  intro index i hi j hj
  have limit : index.val < 25 := index.isLt
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have left := disjointOffsets (stackRoom entry) (entry.valid start.place.wrapperCode (by simp))
    (entry.stackSeparate start.place.wrapperCode (by simp))
    (i := j) (j := 4 * index.val + i) (by rw [stackRoom_size entry]; exact hj)
    (by change 4 * index.val + i < 100; omega)
  exact Ne.symm left

private theorem saved_cells_disjoint {start : Invocation} (entry : Entry start) (region : Region)
    (valid : region.valid) (apart : start.place.stack.disjoint region) {i : Nat} (within : i < region.size) :
    (prelude start.cpu).mem.cells (region.base + BitVec.ofNat 64 i) =
      start.cpu.mem.cells (region.base + BitVec.ofNat 64 i) := by
  rw [prelude_stack_stores]
  apply stored_stack_cells_outside
  intro row member j hj
  have ⟨bound, aligned⟩ := stackStores_aligned start.cpu row member
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have chosen := disjointOffsets (stackRoom entry) valid apart
    (i := row.1 + j) (j := i) (by rw [stackRoom_size entry]; omega) within
  have place : start.place.stack.base = stackBase start.cpu := congrArg Region.base entry.stackPlacement
  exact Ne.symm (place ▸ chosen)

private theorem saved_word_disjoint {start : Invocation} (entry : Entry start) (region : Region)
    (valid : region.valid) (apart : start.place.stack.disjoint region) {i : Nat} (within : i + 8 ≤ region.size) :
    (prelude start.cpu).mem.read64 (region.base + BitVec.ofNat 64 i) =
      start.cpu.mem.read64 (region.base + BitVec.ofNat 64 i) := by
  apply read64_eq_of_cells
  intro j hj
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact saved_cells_disjoint entry region valid apart (by omega)

private theorem entered_wrapper {start : Invocation} (entry : Entry start) :
    ∃ rows, WrapperSteps start.place.code rows start.cpu (prelude start.cpu) ∧ rows.length = 7 ∧
      rows.map projectRow = preludePublic start.cpu ∧
      HasImage start.place.code (prelude start.cpu).mem := by
  have originalAligned : start.cpu.spAligned = true := by
    simp [State.spAligned, mask_aligned _ entry.stackAlign]
  have alignment := mask_aligned _ (stackBase_aligned entry)
  have frameLoc : start.place.stack.base = stackBase start.cpu := congrArg Region.base entry.stackPlacement
  have separate := stackAwayFromWrapper entry
  have writable := entry.stackWritable
  rw [frameLoc] at separate writable
  exact replay_prelude entry.wrapperImage entry.running entry.pc originalAligned alignment separate writable

def invocationPrefix (start : Invocation) : List PublicRow :=
  preludePublic start.cpu ++ publicSchedule [7, 8, 9, 10, 11, 12, 13, 14]
    (stackBase start.cpu) start.place.header.base 0

set_option maxRecDepth 8192 in
theorem reaches_reader {start : Invocation} (entry : Entry start) :
    ∃ rows, WrapperSteps start.place.code rows start.cpu (beforeCall start).cpu ∧ rows.length = 15 ∧
      rows.map projectRow = invocationPrefix start ∧
      HasImage start.place.code (beforeCall start).cpu.mem := by
  obtain ⟨_, entered, headSize, headShape, image⟩ := entered_wrapper entry
  let ready := prelude start.cpu
  have ⟨sp, pc, status, input, _⟩ := prelude_placement start.cpu
  have preparedPC : ready.pc = start.place.code + 28#64 := pc.trans (congrArg (· + 28#64) entry.pc)
  have active : ready.status = .Running := status.trans entry.running
  have aligned : ready.spAligned = true := by
    rw [State.spAligned, show ready.sp = stackBase start.cpu from sp]
    simp [mask_aligned _ (stackBase_aligned entry)]
  have stackLoc : ready.sp = start.place.stack.base := sp.trans (congrArg Region.base entry.stackPlacement).symm
  have away : StackDisjointFromImage start.place.code ready.sp := stackLoc.symm ▸ stackAwayFromWrapper entry
  have writable : StackWritable ready.mem ready.sp := by
    intro off within
    change (prelude start.cpu).mem.canWrite (ready.sp + BitVec.ofNat 64 off) 8 = true
    rw [prelude_stack_stores, storeStack_canWrite, stackLoc]
    exact entry.stackWritable off within
  have offset : ready.mem.canRead (ready.readReg64 .x0 + 8#64) 8 = true := by
    change (prelude start.cpu).mem.canRead ((prelude start.cpu).readReg64 .x0 + 8#64) 8 = true
    rw [prelude_stack_stores, input, entry.headerArg]
    exact storeStack_stillReadable _ _ _ _ _ entry.offsetsReadable.1
  have count : ready.mem.canRead (ready.readReg64 .x0 + 16#64) 8 = true := by
    change (prelude start.cpu).mem.canRead ((prelude start.cpu).readReg64 .x0 + 16#64) 8 = true
    rw [prelude_stack_stores, input, entry.headerArg]
    exact storeStack_stillReadable _ _ _ _ _ entry.offsetsReadable.2
  obtain ⟨_, call, suffix, suffixShape, finalImage⟩ := replay_prepare_reader (s := ready) image active preparedPC aligned writable
    offset count away
  refine ⟨_, entered.append call, by simp [headSize, suffix], ?_, finalImage⟩
  rw [List.map_append, headShape, suffixShape]
  change preludePublic start.cpu ++ publicSchedule _ (prelude start.cpu).sp
    ((prelude start.cpu).readReg64 .x0) 0 = invocationPrefix start
  rw [sp, input, entry.headerArg]
  rfl

private def inputCount (start : Invocation) : Addr :=
  start.cpu.mem.read64 (start.place.header.base + 16#64)

def beforeCallStores (start : Invocation) : List (Nat × Addr) :=
  stackStores start.cpu ++ [(96, start.place.payload.base), (104, inputCount start)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem beforeCall_memory {start : Invocation} (entry : Entry start) :
    (beforeCall start).cpu.mem = storeStack (stackBase start.cpu) start.cpu.mem (beforeCallStores start) := by
  let s := prelude start.cpu
  have ⟨sp, _, _, arg, _⟩ := prelude_placement start.cpu
  have header := arg.trans entry.headerArg
  have valid := entry.valid start.place.header (by simp)
  have apart := entry.stackSeparate start.place.header (by simp)
  have off := saved_word_disjoint entry start.place.header valid apart (i := 8) (by have := entry.headerSize; omega)
  have len := saved_word_disjoint entry start.place.header valid apart (i := 16) entry.headerSize
  have address : s.readReg64 .x0 + s.mem.read64 (s.readReg64 .x0 + 8#64) = start.place.payload.base := by
    change (prelude start.cpu).readReg64 .x0 + (prelude start.cpu).mem.read64
      ((prelude start.cpu).readReg64 .x0 + 8#64) = _
    rw [header]
    change start.place.header.base + (prelude start.cpu).mem.read64
      (start.place.header.base + BitVec.ofNat 64 8) = _
    rw [off]
    exact entry.payloadOffset
  have count : s.mem.read64 (s.readReg64 .x0 + 16#64) = inputCount start := by
    change (prelude start.cpu).mem.read64 ((prelude start.cpu).readReg64 .x0 + 16#64) = _
    rw [header]
    exact len
  change (makeSpan s).mem = _
  change (s.mem.write64 (s.sp + 96#64) (s.readReg64 .x0 + s.mem.read64 (s.readReg64 .x0 + 8#64))).write64
    (s.sp + 104#64) (s.mem.read64 (s.readReg64 .x0 + 16#64)) = _
  rw [address, count]
  change ((prelude start.cpu).mem.write64 ((prelude start.cpu).sp + 96#64) _).write64
    ((prelude start.cpu).sp + 104#64) _ = _
  rw [sp, prelude_stack_stores, beforeCallStores]
  simp [storeStack, List.foldl_append]

theorem beforeStores_bounded (start : Invocation) {row : Nat × Addr}
    (member : row ∈ beforeCallStores start) : row.1 + 8 ≤ 128 := by
  unfold beforeCallStores at member
  rcases List.mem_append.mp member with saved | localSpan
  · obtain ⟨bound, aligned⟩ := stackStores_aligned start.cpu row saved
    omega
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at localSpan
    rcases localSpan with rfl | rfl <;> simp

private theorem beforeCall_cells_disjoint {start : Invocation} (entry : Entry start) (region : Region)
    (valid : region.valid) (apart : start.place.stack.disjoint region) {i : Nat} (within : i < region.size) :
    (beforeCall start).cpu.mem.cells (region.base + BitVec.ofNat 64 i) =
      start.cpu.mem.cells (region.base + BitVec.ofNat 64 i) := by
  rw [beforeCall_memory entry]
  apply stored_stack_cells_outside
  intro row member j hj
  have bound := beforeStores_bounded start member
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have chosen := disjointOffsets (stackRoom entry) valid apart
    (i := row.1 + j) (j := i) (by rw [stackRoom_size entry]; omega) within
  have place : start.place.stack.base = stackBase start.cpu := congrArg Region.base entry.stackPlacement
  exact Ne.symm (place ▸ chosen)

private theorem loaded_reader {start : Invocation} (entry : Entry start) :
    Snappy.ReadLength.ARM64.HasImage start.place.readerCode.base (beforeCall start).cpu.mem := by
  intro index
  have limit : index.val < 24 := index.isLt
  let reader := start.place.readerCode
  let pc := reader.base + BitVec.ofNat 64 (4 * index.val)
  obtain ⟨aligned, executable, word⟩ := entry.readerImage index
  have stable : (beforeCall start).cpu.mem.read32 pc = start.cpu.mem.read32 pc := by
    apply read32_eq_of_cells
    intro i hi
    change (beforeCall start).cpu.mem.cells (reader.base + BitVec.ofNat 64 (4 * index.val) + BitVec.ofNat 64 i) = _
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    apply beforeCall_cells_disjoint entry reader (entry.valid reader (by simp [reader]))
      (entry.stackSeparate reader (by simp [reader]))
    change 4 * index.val + i < 96
    omega
  refine ⟨aligned, ?_, stable.trans word⟩
  change (beforeCall start).cpu.mem.canExec pc 4 = true
  rw [beforeCall_memory entry, storeStack_canExec]
  exact executable

private theorem reader_payload {start : Invocation} (entry : Entry start) :
    ∀ i byte, start.place.bytes[i]? = some byte →
      let address := start.place.payload.base + BitVec.ofNat 64 i
      (beforeCall start).cpu.mem.canRead address 1 = true ∧
        (beforeCall start).cpu.mem.read8 address = byte.toBitVec := by
  intro i byte nth
  have limit : i < start.place.bytes.length := by
    by_cases below : i < start.place.bytes.length
    · exact below
    · rw [List.getElem?_eq_none (by omega)] at nth
      cases nth
  have size := entry.payloadSize
  have valid := entry.valid start.place.payload (by simp)
  have apart := entry.stackSeparate start.place.payload (by simp)
  have same := beforeCall_cells_disjoint entry start.place.payload valid apart (i := i) (by omega)
  have original := entry.payloadReadable i byte nth
  refine ⟨?_, ?_⟩
  · rw [beforeCall_memory entry]
    exact storeStack_stillReadable _ _ _ _ _ original.1
  · simpa only [Memory.read8, same] using original.2

private theorem beforeStores_aligned (start : Invocation) :
    ∀ row ∈ beforeCallStores start, row.1 < 128 ∧ row.1 % 8 = 0 := by
  intro row member
  unfold beforeCallStores at member
  rcases List.mem_append.mp member with saved | localData
  · exact stackStores_aligned start.cpu row saved
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at localData
    rcases localData with rfl | rfl <;> simp

private theorem reader_descriptor_memory {start : Invocation} (entry : Entry start) :
    (beforeCall start).cpu.mem.read64 (localSpan start).base = start.place.payload.base ∧
    ((beforeCall start).cpu.mem.read64 ((localSpan start).base + 8#64)).toNat = start.place.bytes.length := by
  have whereStack : start.place.stack.base = stackBase start.cpu := congrArg Region.base entry.stackPlacement
  let base := stackBase start.cpu
  have low := stored_stack_word base start.cpu.mem (beforeCallStores start) 96
    (by decide) (by decide) (beforeStores_aligned start)
  have high := stored_stack_word base start.cpu.mem (beforeCallStores start) 104
    (by decide) (by decide) (beforeStores_aligned start)
  have count := entry.count
  change (inputCount start).toNat = start.place.bytes.length at count
  simp only [beforeCallStores, List.foldl_append, List.foldl_cons, List.foldl_nil] at low high
  rw [beforeCall_memory entry]
  refine ⟨?_, ?_⟩
  · simpa [localSpan, whereStack, base, beforeCallStores] using low
  · have copied : (storeStack base start.cpu.mem (beforeCallStores start)).read64 (base + 104#64) = inputCount start := by
      simpa [beforeCallStores] using high
    simp only [localSpan, whereStack, BitVec.add_assoc]
    exact (congrArg BitVec.toNat copied).trans count

private theorem beforeCall_stack_readable {start : Invocation} (entry : Entry start) (o : Nat)
    (within : o + 8 ≤ 128) :
    (beforeCall start).cpu.mem.canRead (start.place.stack.base + BitVec.ofNat 64 o) 8 = true := by
  rw [beforeCall_memory entry]
  exact storeStack_stillReadable _ _ _ _ _ (entry.stackReadable o within)

private theorem beforeCall_stack_writable {start : Invocation} (entry : Entry start) (o : Nat)
    (within : o + 8 ≤ 128) :
    (beforeCall start).cpu.mem.canWrite (start.place.stack.base + BitVec.ofNat 64 o) 8 = true := by
  rw [beforeCall_memory entry, storeStack_canWrite]
  exact entry.stackWritable o within

private theorem reader_return_outside (start : Invocation) :
    Snappy.ReadLength.ARM64.Outside (start.place.code + readerDelta) (start.place.code + 60#64) := by
  intro reader same
  have bad : ProgramSite.wrapper ⟨15, by decide⟩ = .reader reader :=
    observation_unique start.place.code start.cpu same
  cases bad

private theorem local_outside_span {start : Invocation} (entry : Entry start) :
    (localLength start).disjoint (localSpan start) := by
  have space := stackRoom_size entry
  have a := offsetNat (stackRoom entry) (i := 96) (by omega : 96 < start.place.stack.size)
  have b := offsetNat (stackRoom entry) (i := 112) (by omega : 112 < start.place.stack.size)
  unfold localSpan localLength Region.disjoint
  change 16 = 0 ∨ 16 = 0 ∨ _ ∨ _
  refine Or.inr (Or.inr (Or.inr ?_))
  change (start.place.stack.base + BitVec.ofNat 64 96).toNat + 16 ≤
    (start.place.stack.base + BitVec.ofNat 64 112).toNat
  rw [a, b] <;> omega

private theorem local_alignment {start : Invocation} (entry : Entry start) (i : Nat)
    (within : i < 128) (aligned : i % 8 = 0) :
    (start.place.stack.base + BitVec.ofNat 64 i).toNat % 8 = 0 := by
  have frame : start.place.stack.base = stackBase start.cpu := congrArg Region.base entry.stackPlacement
  have alignedFrame : start.place.stack.base.toNat % 16 = 0 := frame.symm ▸ stackBase_aligned entry
  have bound : i < start.place.stack.size := by rwa [stackRoom_size entry]
  rw [offsetNat (stackRoom entry) bound]
  omega

theorem reader_arguments_agree {start : Invocation} (entry : Entry start) :
    (beforeCall start).cpu.readReg64 .x0 = (localSpan start).base ∧
    (beforeCall start).cpu.readReg64 .x1 = (localLength start).base ∧
    (beforeCall start).cpu.readReg64 .lr = start.place.code + 60#64 ∧
    (beforeCall start).cpu.sp.toNat % 16 = 0 := by
  have frame : start.place.stack.base = stackBase start.cpu := congrArg Region.base entry.stackPlacement
  have readySP := (prelude_placement start.cpu).1
  obtain ⟨arg0, arg1, _, link, stack, _⟩ := called_reader_registers start.place.code (prelude start.cpu)
  refine ⟨?_, ?_, link, ?_⟩
  · simpa [beforeCall, localSpan, frame, readySP] using arg0
  · simpa [beforeCall, localLength, frame, readySP] using arg1
  · exact (stack.trans readySP).symm ▸ stackBase_aligned entry

set_option maxRecDepth 8192 in
/-- The wrapper establishes the local reader's ordinary contract from the
original caller grants and its own initialized stack descriptor. -/
theorem establishes_reader_entry {start : Invocation} (entry : Entry start) :
    Snappy.ReadLength.ARM64.callEntry (beforeCall start) := by
  have stack := stackRoom entry
  have span := span_in_stack entry
  have output := length_in_stack entry
  have image := loaded_reader entry
  have code := entry.valid start.place.readerCode (by simp)
  have input := entry.valid start.place.payload (by simp)
  have apartCode := subregion_disjoint output (entry.stackSeparate start.place.readerCode (by simp))
  have apartInput := subregion_disjoint output (entry.stackSeparate start.place.payload (by simp))
  have ⟨arg0, arg1, link, aligned⟩ := reader_arguments_agree entry
  have ⟨payload, size⟩ := reader_descriptor_memory entry
  have running : (beforeCall start).cpu.status = .Running := by
    change start.cpu.status = .Running
    exact entry.running
  have cont := reader_return_outside start
  have returned : Snappy.ReadLength.ARM64.Outside start.place.readerCode.base
      ((beforeCall start).cpu.readReg64 .lr) := by rwa [link]
  refine ⟨code, subregion_valid stack span, input, subregion_valid stack output, by change 16 ≤ 16; decide,
    entry.payloadSize, by change 16 ≤ 16; decide, apartCode, local_outside_span entry, apartInput,
    local_alignment entry 96 (by decide) (by decide), local_alignment entry 112 (by decide) (by decide),
    aligned, rfl, running, returned, image, arg0, arg1, payload, size, ?_, ?_, ?_, ?_, reader_payload entry⟩
  · exact beforeCall_stack_readable entry 96 (by decide)
  · simpa [beforeCall, readerPlacement, localSpan, BitVec.add_assoc] using beforeCall_stack_readable entry 104 (by decide)
  · exact beforeCall_stack_writable entry 112 (by decide)
  · simpa [beforeCall, readerPlacement, localLength, BitVec.add_assoc] using beforeCall_stack_writable entry 120 (by decide)

end Snappy.GetUncompressedLength.ARM64

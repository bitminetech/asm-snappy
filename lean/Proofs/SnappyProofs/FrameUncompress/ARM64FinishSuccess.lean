import SnappyProofs.FrameUncompress.ARM64Published
import SnappyProofs.FrameUncompress.ARM64LoopExecution
import SnappyProofs.FrameUncompress.ARM64PublishTrace

namespace Snappy.FrameUncompress.ARM64

open Arm64 SnappyProofs.ARM64Memory
open Snappy.ReadLength.ARM64 (Region containsOffset)
open Snappy.UncompressBlock.ARM64 (Access ByteView)

set_option maxRecDepth 23000
set_option maxHeartbeats 6500000

private theorem wordApartFromImage {origin : Invocation} (entry : Entry origin)
    {region : Region} {dest : Addr} (owned : region ∈ mutableRegions origin)
    (word : region.contains ⟨dest, 8⟩) : WordOutsideImage origin.code dest := by
  have valid := entry.valid region (List.mem_append_right _ owned)
  have codeValid := entry.valid (wrapperRegion origin) (by simp [codeRegions])
  have disjoint := entry.writesSeparate region owned (wrapperRegion origin) (by simp [codeRegions])
  intro site lane small i inside aliasing
  have size := site.isLt
  change site.val < 144 at size
  have codeByte := containsOffset codeValid (i := 4 * site.val + lane) (width := 1)
    (by change 4 * site.val + lane + 1 ≤ 576; omega) (by decide)
  rw [BitVec.ofNat_add, ← BitVec.add_assoc] at codeByte
  exact regionPointDisjoint disjoint (regionLane valid word inside) (aliasing ▸ codeByte)

private theorem unchangedByPublication {base : Addr} {s : State} {dest : Addr}
    (first : ∀ i < 8, dest ≠ s.readReg64 .x23 + BitVec.ofNat 64 i)
    (second : ∀ i < 8, dest ≠ s.readReg64 .x22 + 8#64 + BitVec.ofNat 64 i)
    (third : ∀ i < 8, dest ≠ s.readReg64 .x22 + 16#64 + BitVec.ofNat 64 i) :
    (published base s).mem.cells dest = s.mem.cells dest := by
  rw [publishMemory]
  unfold publishedMemory
  rw [write64_cells_outside _ _ _ _ third, write64_cells_outside _ _ _ _ second,
    write64_cells_outside _ _ _ _ first]

structure PublicationLocations (origin : Invocation) : Prop where
  count : (outputRegion origin).contains ⟨origin.output + 16#64, 8⟩
  offset : (outputRegion origin).contains ⟨origin.output + 8#64, 8⟩
  consumed : (consumedRegion origin).contains ⟨origin.consumed, 8⟩

theorem publicationLocations {origin : Invocation} (entry : Entry origin) (room : 24 ≤ origin.capacity) :
    PublicationLocations origin := by
  have valid := entry.valid (outputRegion origin) (by simp [mutableRegions])
  exact ⟨containsOffset valid (i := 16) (by change 24 ≤ max 8 origin.capacity; omega) (by decide),
    containsOffset valid (i := 8) (by change 16 ≤ max 8 origin.capacity; omega) (by decide),
    ⟨Nat.le_refl _, Nat.le_refl _⟩⟩

theorem publicationGrants {origin : Invocation} {s : State} (entry : Entry origin)
    (memory : MemoryFrame origin s.mem) (layout : HeaderValues origin.output origin.consumed s)
    (slots : PublicationLocations origin) : PublishGrants origin.code s := by
  have output := memory.writeGrant entry (region := outputRegion origin) (by simp [mutableRegions])
  have consumed := memory.writeGrant entry (region := consumedRegion origin) (by simp [mutableRegions])
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [layout.reported]
    exact consumed _ _ (by decide) slots.consumed
  · rw [layout.output]
    exact output _ _ (by decide) slots.offset
  · rw [layout.output]
    exact output _ _ (by decide) slots.count
  · rw [layout.reported]
    exact wordApartFromImage entry (by simp [mutableRegions]) slots.consumed
  · rw [layout.output]
    exact wordApartFromImage entry (by simp [mutableRegions]) slots.offset
  · rw [layout.output]
    exact wordApartFromImage entry (by simp [mutableRegions]) slots.count

theorem publishedFrame {origin : Invocation} {s : State} (entry : Entry origin)
    (memory : MemoryFrame origin s.mem) (layout : HeaderValues origin.output origin.consumed s)
    (slots : PublicationLocations origin) : MemoryFrame origin (published origin.code s).mem := by
  rw [publishMemory, publishedMemory, layout.output, layout.reported]
  exact ((memory.writeWord entry (by simp [mutableRegions]) slots.consumed _).writeWord entry
    (by simp [mutableRegions]) slots.offset _).writeWord entry (by simp [mutableRegions]) slots.count _

private theorem publishedSaved {origin : Invocation} {s : State} (entry : Entry origin)
    (saved : Saved origin.cpu s.mem) (layout : HeaderValues origin.output origin.consumed s)
    (slots : PublicationLocations origin) : Saved origin.cpu (published origin.code s).mem := by
  apply saved.keeps
  intro offset within
  have frameEq : frameBase origin.cpu = (frameRegion origin).base := by
    change origin.cpu.sp - 144#64 = origin.stack - 144#64
    rw [entry.initialSP]
  have point := frameWindow entry (offset := offset) (n := 1) (by omega) (by decide)
  rw [← frameEq] at point
  have separated := entry.mutableSeparate
  change [frameRegion origin, outputRegion origin, consumedRegion origin].Pairwise Region.disjoint at separated
  have outputApart : (frameRegion origin).disjoint (outputRegion origin) :=
    (List.pairwise_cons.mp separated).1 _ (by simp)
  have consumedApart : (frameRegion origin).disjoint (consumedRegion origin) :=
    (List.pairwise_cons.mp separated).1 _ (by simp)
  have outValid := entry.valid (outputRegion origin) (by simp [mutableRegions])
  have reportValid := entry.valid (consumedRegion origin) (by simp [mutableRegions])
  apply unchangedByPublication
  · rw [layout.reported]
    intro i small aliasing
    exact regionPointDisjoint consumedApart point (aliasing.symm ▸ regionLane reportValid slots.consumed small)
  · rw [layout.output]
    intro i small aliasing
    exact regionPointDisjoint outputApart point (aliasing.symm ▸ regionLane outValid slots.offset small)
  · rw [layout.output]
    intro i small aliasing
    exact regionPointDisjoint outputApart point (aliasing.symm ▸ regionLane outValid slots.count small)

private theorem publishedPayload {origin : Invocation} {s : State} (entry : Entry origin)
    {bytes : ByteArray} (layout : HeaderValues origin.output origin.consumed s)
    (prior : ByteView s.mem (origin.output + 24#64) bytes)
    (room : 24 + bytes.size ≤ origin.capacity) (slots : PublicationLocations origin) :
    ByteView (published origin.code s).mem (origin.output + 24#64) bytes := by
  let prefixRegion : Region := ⟨origin.output, 24⟩
  let payload := slice (outputRegion origin) 24 bytes.size
  have fits : 24 + bytes.size ≤ (outputRegion origin).size := by change 24 + bytes.size ≤ max 8 origin.capacity; omega
  have prefixValid : prefixRegion.valid := by
    have ending := entry.outputEnd
    change origin.output.toNat + max 8 origin.capacity < 2 ^ 64 at ending
    change origin.output.toNat + 24 ≤ 2 ^ 64
    omega
  have payloadValid : payload.valid := Nat.le_of_lt (sliceEnd entry.outputEnd fits)
  have apart : payload.disjoint prefixRegion := by
    right
    right
    right
    change origin.output.toNat + 24 ≤ (origin.output + BitVec.ofNat 64 24).toNat
    have address : (origin.output + 24#64).toNat = origin.output.toNat + 24 :=
      sliceAddress entry.outputEnd (offset := 24) (by change 24 ≤ max 8 origin.capacity; omega)
    rw [address]
    exact Nat.le_refl _
  have offset : prefixRegion.contains ⟨origin.output + 8#64, 8⟩ :=
    containsOffset prefixValid (i := 8) (by change 16 ≤ 24; decide) (by decide)
  have count : prefixRegion.contains ⟨origin.output + 16#64, 8⟩ :=
    containsOffset prefixValid (i := 16) (by change 24 ≤ 24; decide) (by decide)
  have separated := entry.mutableSeparate
  change [frameRegion origin, outputRegion origin, consumedRegion origin].Pairwise Region.disjoint at separated
  have other : (outputRegion origin).disjoint (consumedRegion origin) :=
    (List.pairwise_cons.mp (List.pairwise_cons.mp separated).2).1 _ (by simp)
  have reportApart := sliceSeparate entry.outputEnd fits other
  have reportValid := entry.valid (consumedRegion origin) (by simp [mutableRegions])
  intro i within
  have atByte := containsOffset payloadValid (i := i) (width := 1)
    (by change i + 1 ≤ bytes.size; omega) (by decide)
  have h : (published origin.code s).mem.cells (origin.output + 24#64 + BitVec.ofNat 64 i) =
      s.mem.cells (origin.output + 24#64 + BitVec.ofNat 64 i) := by
    apply unchangedByPublication
    · rw [layout.reported]
      intro j small eq
      exact regionPointDisjoint reportApart atByte (eq.symm ▸ regionLane reportValid slots.consumed small)
    · rw [layout.output]
      intro j small eq
      exact regionPointDisjoint apart atByte (eq.symm ▸ regionLane prefixValid offset small)
    · rw [layout.output]
      intro j small eq
      exact regionPointDisjoint apart atByte (eq.symm ▸ regionLane prefixValid count small)
  exact (by simp only [Memory.read8, h] : (published origin.code s).mem.read8 _ = s.mem.read8 _).trans (prior i within)

theorem nativeSuccess {origin : Invocation} {s : State} {output : ByteArray} {consumed : Nat}
    (entry : Entry origin) (success : LoopSuccess origin s output consumed)
    (room : 24 + origin.length ≤ origin.capacity) :
    ∃ finish trace, ActualPath origin 12 trace s finish ∧ ABI origin {origin with cpu := finish} ∧
      finish.status = .Running ∧ finish.pc = origin.cpu.readReg64 .lr ∧ MemoryFrame origin finish.mem ∧
      finish.readReg64 .x0 = 0#64 ∧ finish.mem.read64 origin.output = origin.cpu.mem.read64 origin.output ∧
      finish.mem.read64 origin.consumed = BitVec.ofNat 64 consumed ∧
      finish.mem.read64 (origin.output + 8#64) = 24#64 ∧
      finish.mem.read64 (origin.output + 16#64) = BitVec.ofNat 64 origin.length ∧
      ByteView finish.mem (origin.output + 24#64) output ∧ (∀ earlier, Owned origin earlier trace) ∧
      trace = publicationTrace origin.code origin.output origin.consumed ++ localTrace origin.code (frameRegion origin).base returnSchedule := by
  have located := publicationLocations entry (by omega : 24 ≤ origin.capacity)
  have layout : HeaderValues origin.output origin.consumed s := ⟨success.outputAddress, success.report⟩
  have grants := publicationGrants entry success.memory layout located
  obtain ⟨path, loaded⟩ :=
    publishResult success.frame.image success.frame.running success.publishPC grants
  let next := published origin.code s
  have readable : Snappy.GetUncompressedLength.ARM64.StackReadable next.mem next.sp := by
    intro i finite
    change next.mem.canRead (s.sp + BitVec.ofNat 64 i) 8 = true
    rw [publishMemory, publishedMemory]
    apply write64_keeps_readable
    apply write64_keeps_readable
    apply write64_keeps_readable
    exact success.frame.readable i finite
  have ready : FrameReady origin next :=
    ⟨loaded, success.frame.running, publishedSaved entry success.frame.saved layout located,
      success.frame.frame, success.frame.aligned, readable, success.frame.vectors⟩
  obtain ⟨tail, returnPath, abi, running, link, memory, status, returnOwned, tailTrace⟩ := nativeReturn entry ready rfl
  have post := publishedWords entry layout (by omega : 24 ≤ origin.capacity)
  have usedWord : s.readReg64 .x24 = BitVec.ofNat 64 consumed := by
    apply BitVec.eq_of_toNat_eq
    have finite := (s.readReg64 .x24).isLt
    rw [success.consumes, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by rw [← success.consumes]; exact finite)]
  have sizeWord : s.readReg64 .x21 = BitVec.ofNat 64 origin.length := by
    apply BitVec.eq_of_toNat_eq
    rw [success.requested, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by rw [← success.requested]; exact (s.readReg64 .x21).isLt)]
  have postRead := publishedPayload entry layout success.outputBytes (by rw [success.finished]; exact room) located
  have ambient := publishedFrame entry success.memory layout located
  have count : ActualPath origin 12 (NativeTrace (publicationRows s) ++ tail) s (returned next) :=
    (wrapperNativePath entry path).append returnPath
  have publishedOwned := nativeGrantsOwned entry path (publicationTraceGrants layout located.consumed located.offset located.count path)
  refine ⟨_, _, count, abi, running, link, memory.symm ▸ ambient, ?_, ?_, ?_, ?_, ?_, memory.symm ▸ postRead,
    (fun earlier => (publishedOwned earlier).join (returnOwned _)), ?_⟩
  · rw [status]
    rfl
  · rw [memory]
    exact post.1.trans success.capacity
  · rw [memory, post.2.1, usedWord]
  · rw [memory]
    exact post.2.2.1
  · rw [memory, post.2.2.2, sizeWord]
  · rw [publicationTraceActual path, layout.output, layout.reported, tailTrace]

end Snappy.FrameUncompress.ARM64

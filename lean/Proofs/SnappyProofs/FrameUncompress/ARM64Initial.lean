import SnappyProofs.FrameUncompress.ARM64EntryPrefix
import SnappyProofs.FrameUncompress.ARM64LoopEntry
import SnappyProofs.FrameUncompress.ARM64CaptureTrace
import SnappyProofs.FrameUncompress.ARM64StackPublic

namespace Snappy.FrameUncompress.ARM64

open Arm64 SnappyProofs.ARM64Memory
open Snappy.ReadLength.ARM64 (Region containsOffset)

set_option maxRecDepth 24000
set_option maxHeartbeats 6000000

theorem initialWordStable {s : Invocation} (entry : Entry s) {region : Region}
    (separate : (frameRegion s).disjoint region) (regionValid : region.valid) {offset : Nat}
    (fits : offset + 8 ≤ region.size) :
    (prologue s.cpu).mem.read64 (region.base + BitVec.ofNat 64 offset) =
      s.cpu.mem.read64 (region.base + BitVec.ofNat 64 offset) := by
  apply read64_eq_of_cells
  intro lane inside
  have point := containsOffset regionValid (i := offset + lane) (width := 1) (by omega) (by decide)
  rw [BitVec.ofNat_add, ← BitVec.add_assoc] at point
  exact frameKeepsCells entry (fun conflict => regionPointDisjoint separate conflict point)

theorem initialArguments {s : Invocation} (entry : Entry s) :
    InputReads (prologue s.cpu) ∧
      (captureArguments (prologue s.cpu)).readReg64 .x19 = s.data ∧
      ((captureArguments (prologue s.cpu)).readReg64 .x20).toNat = s.bytes.size ∧
      ((captureArguments (prologue s.cpu)).readReg64 .x21).toNat = s.length ∧
      (captureArguments (prologue s.cpu)).readReg64 .x22 = s.output ∧
      (captureArguments (prologue s.cpu)).readReg64 .x23 = s.consumed ∧
      ((captureArguments (prologue s.cpu)).readReg64 .x9).toNat = s.capacity := by
  let started := prologue s.cpu
  let input := inputRegion s
  let need := requestedRegion s
  let output := outputRegion s
  have inputBorrowed : input ∈ borrowedRegions s := by simp [input, borrowedRegions]
  have needBorrowed : need ∈ borrowedRegions s := by simp [need, borrowedRegions]
  have outputMutable : output ∈ mutableRegions s := by simp [output, mutableRegions]
  have frameOutput : (frameRegion s).disjoint output := by
    have separate := entry.mutableSeparate
    change [frameRegion s, output, consumedRegion s].Pairwise Region.disjoint at separate
    exact List.pairwise_cons.mp separate |>.1 output (by simp)
  have frameInput : (frameRegion s).disjoint input :=
    entry.writesSeparate _ (by simp [mutableRegions]) _ (List.mem_append_right _ inputBorrowed)
  have frameNeed : (frameRegion s).disjoint need :=
    entry.writesSeparate _ (by simp [mutableRegions]) _ (List.mem_append_right _ needBorrowed)
  have inputValid := entry.valid input (by simp [input, borrowedRegions])
  have needValid := entry.valid need (by simp [need, borrowedRegions])
  have outputValid := entry.valid output (by simp [output, mutableRegions])
  have outputEight : 0 + 8 ≤ output.size := by change 8 ≤ max 8 s.capacity; omega
  have r0 : started.readReg64 .x0 = s.input := by
    exact ((frameStateProjection s.cpu).2.2.2 0 (by decide)).trans entry.inputArg
  have r1 : started.readReg64 .x1 = s.wanted := by
    exact ((frameStateProjection s.cpu).2.2.2 1 (by decide)).trans entry.lengthArg
  have r2 : started.readReg64 .x2 = s.output := by
    exact ((frameStateProjection s.cpu).2.2.2 2 (by decide)).trans entry.outputArg
  have r3 : started.readReg64 .x3 = s.consumed := by
    exact ((frameStateProjection s.cpu).2.2.2 3 (by decide)).trans entry.consumedArg
  have fifth : started.mem.read64 (s.input + 8#64) = s.cpu.mem.read64 (s.input + 8#64) :=
    initialWordStable entry frameInput inputValid (offset := 8) (by change 16 ≤ 24; decide)
  have sixth : started.mem.read64 (s.input + 16#64) = s.cpu.mem.read64 (s.input + 16#64) :=
    initialWordStable entry frameInput inputValid (offset := 16) (by change 24 ≤ 24; decide)
  have seventh : started.mem.read64 s.wanted = s.cpu.mem.read64 s.wanted := by
    have h := initialWordStable entry frameNeed needValid (offset := 0) (by change 8 ≤ 8; decide)
    change started.mem.read64 (s.wanted + 0#64) = s.cpu.mem.read64 (s.wanted + 0#64) at h
    simpa only [BitVec.add_zero] using h
  have eighth : started.mem.read64 s.output = s.cpu.mem.read64 s.output := by
    have h := initialWordStable entry frameOutput outputValid outputEight
    change started.mem.read64 (s.output + 0#64) = s.cpu.mem.read64 (s.output + 0#64) at h
    simpa only [BitVec.add_zero] using h
  have inputCanRead := entry.read input (List.mem_append_left _ inputBorrowed)
  have needCanRead := entry.read need (List.mem_append_left _ needBorrowed)
  have outputCanRead := entry.read output (List.mem_append_right _ (by simp [output]))
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change started.mem.canRead (started.readReg64 .x0 + 8#64) 8 = true
    rw [r0]
    exact frameKeepsRead (inputCanRead _ _ (by decide) (containsOffset inputValid (i := 8) (by change 16 ≤ 24; decide) (by decide)))
  · change started.mem.canRead (started.readReg64 .x0 + 16#64) 8 = true
    rw [r0]
    exact frameKeepsRead (inputCanRead _ _ (by decide) (containsOffset inputValid (i := 16) (by change 24 ≤ 24; decide) (by decide)))
  · change started.mem.canRead (started.readReg64 .x1) 8 = true
    rw [r1]
    apply frameKeepsRead
    apply needCanRead _ _ (by decide)
    change s.wanted.toNat ≤ s.wanted.toNat ∧ s.wanted.toNat + 8 ≤ s.wanted.toNat + 8
    exact ⟨Nat.le_refl _, Nat.le_refl _⟩
  · change started.mem.canRead (started.readReg64 .x2) 8 = true
    rw [r2]
    apply frameKeepsRead
    apply outputCanRead _ _ (by decide)
    change s.output.toNat ≤ s.output.toNat ∧ s.output.toNat + 8 ≤ s.output.toNat + max 8 s.capacity
    exact ⟨Nat.le_refl _, by omega⟩
  · change started.readReg64 .x0 + started.mem.read64 (started.readReg64 .x0 + 8#64) = s.data
    rw [r0, fifth]
    exact entry.inputOffset
  · change (started.mem.read64 (started.readReg64 .x0 + 16#64)).toNat = s.bytes.size
    rw [r0, sixth]
    exact entry.inputCount
  · change (started.mem.read64 (started.readReg64 .x1)).toNat = s.length
    rw [r1, seventh]
    exact entry.requested
  · exact r2
  · exact r3
  · change (started.mem.read64 (started.readReg64 .x2)).toNat = s.capacity
    rw [r2, eighth]
    exact entry.sizeWord

def capacityEntryTrace (s : Invocation) : List Snappy.UncompressBlock.ARM64.Access :=
  prologueTrace s ++ (captureTrace s.code s.input s.wanted s.output ++
    sequentialFetch s.code (if s.capacity < 24 then [14, 15] else [14, 15, 16, 17]))

theorem enterCapacity {s : Invocation} (entry : Entry s) :
    ∃ count trace, ActualPath s count trace s.cpu (capacityResult s.code (captureArguments (prologue s.cpu))) ∧
      count ≤ 18 ∧ (∀ earlier, Owned s earlier trace) ∧ trace = capacityEntryTrace s ∧
      (capacityResult s.code (captureArguments (prologue s.cpu))).pc =
        s.code + if s.capacity < 24 + s.length then 496#64 else 72#64 := by
  obtain ⟨begun, image⟩ := enterNativeFrame entry
  obtain ⟨grants, _, _, needed, _, _, capacity⟩ := initialArguments entry
  have framePC : (prologue s.cpu).pc = s.code + 28#64 := by
    rw [(frameStateProjection s.cpu).2.1, entry.initialPC]
  have arguments := capture image entry.running framePC grants
  have exactArgs := capturedTraceActual entry arguments
  have atCapacity : (captureArguments (prologue s.cpu)).pc = s.code + 56#64 := by
    change (prologue s.cpu).pc + 28#64 = _
    rw [framePC, BitVec.add_assoc]
    rfl
  obtain ⟨check, checked, checkCount, branch, listed⟩ :=
    checkCapacity (s := captureArguments (prologue s.cpu)) image entry.running atCapacity
  rw [capacity] at listed
  have pure : ∀ site : Site, site.val ∈ [14, 15, 16, 17] → (decoded site).any noData = true := by decide +kernel
  have covers (site : Site) (inside : site.val ∈ (if s.capacity < 24 then [14, 15] else [14, 15, 16, 17])) :
      (decoded site).any noData = true := by
    apply pure
    split at inside
    · exact List.mem_append_left [16, 17] inside
    · exact inside
  obtain ⟨checks, checkOwned⟩ := stepsOnly entry checked listed covers
  have enterOwned := nativeGrantsOwned entry begun (prologueGrants entry)
  have argsOwned := nativeGrantsOwned entry arguments (captureGrants entry exactArgs)
  refine ⟨7 + (7 + check.length), _, (wrapperNativePath entry begun).append ((wrapperNativePath entry arguments).append checks),
    by omega, (fun earlier => (enterOwned earlier).join ((argsOwned _).join (checkOwned _))), ?_, ?_⟩
  · rw [capacityEntryTrace, prologueTraceActual entry, exactArgs]
  · rw [branch, needed, capacity]

end Snappy.FrameUncompress.ARM64

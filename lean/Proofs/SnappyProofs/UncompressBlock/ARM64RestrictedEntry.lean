import SnappyProofs.UncompressBlock.ARM64ReplayRelation
import SnappyProofs.UncompressBlock.ARM64Complete

namespace Snappy.UncompressBlock.ARM64

open Arm64

def InputByte (initial : State) (address : Address) : Prop :=
  SourceHeaderByte initial address ∨ OutputHeaderByte initial address ∨ SourceByte initial address

def LinkByte (initial : State) (address : Address) : Prop :=
  Region (initial.readReg64 (.gpr 30)) 4 address

def ExecutableByte (initial : State) (address : Address) : Prop :=
  CodeByte initial address ∨ LinkByte initial address

private noncomputable def restrictedPermission (initial : State) (address : Address) : Perm := by
  classical
  exact {
    r := decide (InputByte initial address ∨ OutputByte initial address)
    w := decide (OutputByte initial address)
    x := decide (ExecutableByte initial address)
    lazyFree := decide (OutputByte initial address)
    anon := false
  }

/-- Remove every grant except the call's owned ranges. Initially dirty
destination cells have no readable contents in this restricted execution. -/
noncomputable def restrictedMemory (initial : State) : Memory := by
  classical
  exact ⟨fun address =>
    some (some (restrictedPermission initial address),
      if InputByte initial address ∨ ExecutableByte initial address then initial.mem.read8 address else 0)⟩

open scoped Classical in
theorem restricted_cells_equal (left right : State) (address : Address)
    (readable : InputByte left address ↔ InputByte right address)
    (writable : OutputByte left address ↔ OutputByte right address)
    (executable : ExecutableByte left address ↔ ExecutableByte right address)
    (contents : (if InputByte left address ∨ ExecutableByte left address then left.mem.read8 address else 0) =
      (if InputByte right address ∨ ExecutableByte right address then right.mem.read8 address else 0)) :
    (restrictedMemory left).cells address = (restrictedMemory right).cells address := by
  classical
  have permissions : restrictedPermission left address = restrictedPermission right address := by
    simp only [restrictedPermission, readable, writable, executable]
  simp only [restrictedMemory, permissions, contents]

noncomputable def restrictedState (initial : State) : State :=
  { initial with mem := restrictedMemory initial }

theorem restricted_read (initial : State) (address : Address) :
    ((restrictedMemory initial).perm address).r = true ↔ InputByte initial address ∨ OutputByte initial address := by
  classical
  simp [restrictedMemory, restrictedPermission, Memory.perm, Perm.rwx]

theorem restricted_write (initial : State) (address : Address) :
    ((restrictedMemory initial).perm address).w = true ↔ OutputByte initial address := by
  classical
  simp [restrictedMemory, restrictedPermission, Memory.perm, Perm.rwx]

theorem restricted_exec (initial : State) (address : Address) :
    ((restrictedMemory initial).perm address).x = true ↔ ExecutableByte initial address := by
  classical
  simp [restrictedMemory, restrictedPermission, Memory.perm, Perm.rwx]

theorem restricted_uninitialized (initial : State) (address : Address) :
    (restrictedMemory initial).isLazyFree address = true ↔ OutputByte initial address := by
  classical
  simp [restrictedMemory, restrictedPermission, Memory.isLazyFree]

private theorem restricted_contents (initial : State) (address : Address)
    (owned : InputByte initial address ∨ ExecutableByte initial address) :
    (restrictedMemory initial).read8 address = initial.mem.read8 address := by
  classical
  simp [restrictedMemory, Memory.read8, owned]

private theorem address_window (initial : State) {index lane : Nat}
    (indexIn : index < 95) (laneIn : lane < 4) :
    CodeByte initial (initial.pc + BitVec.ofNat 64 (4 * index) + BitVec.ofNat 64 lane) := by
  refine ⟨4 * index + lane, by change 4 * index + lane < 4 * 95; omega, ?_⟩
  rw [BitVec.ofNat_add, BitVec.add_assoc]

private theorem code_can_execute {initial : State} (entry : CallEntry initial)
    (address : Address) (code : CodeByte initial address) : (initial.mem.perm address).x = true := by
  obtain ⟨offset, valid, rfl⟩ := code
  have indexIn : offset / 4 < 95 := by change offset < 4 * 95 at valid; omega
  have fitted : 4 * (offset / 4) + offset % 4 = offset := by omega
  have codeExec := (entry.image (offset / 4) indexIn).2.1
  have permissions := (perm_bytes initial.mem (·.x) _ _).mp codeExec (offset % 4) (by omega)
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, fitted] at permissions
  exact permissions

theorem executable_grant {initial : State} (entry : CallEntry initial)
    (address : Address) (owned : ExecutableByte initial address) : (initial.mem.perm address).x = true := by
  rcases owned with code | ⟨offset, valid, rfl⟩
  · exact code_can_execute entry address code
  · exact (perm_bytes initial.mem (·.x) _ _).mp entry.linkExecutable offset valid

private theorem read_grant (memory : Memory) {base : Address} {size : Nat}
    (granted : memory.canRead base size = true) {address : Address} (owned : Region base size address) :
    (memory.perm address).r = true ∧ memory.isLazyFree address = false := by
  obtain ⟨offset, valid, rfl⟩ := owned
  simp only [Memory.canRead, Bool.and_eq_true, perm_bytes, noLazy_bytes] at granted
  exact ⟨granted.1 offset valid, granted.2 offset valid⟩

private theorem input_grant {initial : State} (entry : CallEntry initial)
    (address : Address) (owned : InputByte initial address) :
    (initial.mem.perm address).r = true ∧ initial.mem.isLazyFree address = false := by
  rcases owned with sourceHeader | outputHeader | source
  · exact read_grant _ entry.sourceSpanReadable sourceHeader
  · exact read_grant _ entry.outputSpanReadable outputHeader
  · exact read_grant _ entry.sourceReadable source

private theorem output_grant {initial : State} (entry : CallEntry initial)
    {address : Address} (owned : OutputByte initial address) :
    (initial.mem.perm address).w && !(initial.mem.perm address).x = true := by
  obtain ⟨offset, valid, rfl⟩ := owned
  exact (perm_bytes initial.mem (fun p => p.w && !p.x) _ _).mp entry.outputWritable offset valid

private theorem output_not_executable {initial : State} (entry : CallEntry initial)
    {address : Address} (owned : OutputByte initial address) : ¬ ExecutableByte initial address := by
  intro executable
  simpa [executable_grant entry address executable] using output_grant entry owned

theorem restricted_refines {initial : State} (entry : CallEntry initial) :
    StateRefines (restrictedState initial) initial := by
  refine ⟨rfl, ?_⟩
  change MemoryRefines (restrictedMemory initial) initial.mem
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro address read
    rcases (restricted_read initial address).mp read with input | ⟨offset, valid, rfl⟩
    · exact (input_grant entry address input).1
    · exact (perm_bytes initial.mem (·.r) _ _).mp entry.outputReadable offset valid
  · intro address write
    simp only [Bool.and_eq_true] at write
    exact output_grant entry ((restricted_write initial address).mp write.1)
  · intro address executable
    exact executable_grant entry address ((restricted_exec initial address).mp executable)
  · intro address read initialized
    rcases (restricted_read initial address).mp read with input | output
    · exact (input_grant entry address input).2
    · have bad := (restricted_uninitialized initial address).mpr output
      rw [bad] at initialized
      cases initialized
  · intro address visible
    apply restricted_contents
    rcases visible with ⟨readable, initialized⟩ | executable
    · rcases (restricted_read initial address).mp readable with input | output
      · exact .inl input
      · have bad := (restricted_uninitialized initial address).mpr output
        rw [bad] at initialized
        cases initialized
    · exact .inr ((restricted_exec initial address).mp executable)

private theorem restricted_input_canRead {initial : State} (base : Address) (width : Nat)
    (owned : ∀ lane < width, InputByte initial (base + BitVec.ofNat 64 lane))
    (separated : ∀ lane < width, ¬ OutputByte initial (base + BitVec.ofNat 64 lane)) :
    (restrictedMemory initial).canRead base width = true := by
  simp only [Memory.canRead, Bool.and_eq_true, perm_bytes, noLazy_bytes]
  refine ⟨fun lane valid => (restricted_read _ _).mpr (.inl (owned lane valid)), fun lane valid => ?_⟩
  cases lazy : (restrictedMemory initial).isLazyFree (base + BitVec.ofNat 64 lane)
  · rfl
  · exact (separated lane valid ((restricted_uninitialized _ _).mp lazy)).elim

private theorem restricted_canExec (initial : State) (base : Address) (width : Nat)
    (owned : ∀ lane < width, ExecutableByte initial (base + BitVec.ofNat 64 lane)) :
    (restrictedMemory initial).canExec base width = true :=
  (perm_bytes _ _ _ _).mpr (fun lane valid => (restricted_exec _ _).mpr (owned lane valid))

private theorem restricted_span_word {initial : State} (base : Address)
    (owned : ∀ lane < 8, InputByte initial (base + BitVec.ofNat 64 lane)) :
    (restrictedMemory initial).read64 base = initial.mem.read64 base := by
  have view := readSized_eq_of_lanes (small := restrictedMemory initial) (big := initial.mem)
    (base := base) .X64 false (fun lane inside => restricted_contents _ _ (.inl (owned lane inside)))
  exact view

private theorem span_word_region (base : Address) {after lane : Nat} (valid : after + lane < 16) :
    Region base 16 (base + BitVec.ofNat 64 after + BitVec.ofNat 64 lane) := by
  refine ⟨after + lane, valid, ?_⟩
  rw [BitVec.ofNat_add, BitVec.add_assoc]

private theorem restricted_coordinates (initial : State) :
    sourceBase (restrictedState initial) = sourceBase initial ∧ sourceSize (restrictedState initial) = sourceSize initial ∧
    outputBase (restrictedState initial) = outputBase initial ∧ outputSize (restrictedState initial) = outputSize initial := by
  have sourceStart := restricted_span_word (initial := initial) (sourceSpan initial)
    (fun lane valid => .inl ⟨lane, by omega, rfl⟩)
  have sourceEnd := restricted_span_word (initial := initial) (sourceSpan initial + 8)
    (fun lane valid => .inl (span_word_region _ (by omega : 8 + lane < 16)))
  have outputStart := restricted_span_word (initial := initial) (outputSpan initial)
    (fun lane valid => .inr (.inl ⟨lane, by omega, rfl⟩))
  have outputEnd := restricted_span_word (initial := initial) (outputSpan initial + 8)
    (fun lane valid => .inr (.inl (span_word_region _ (by omega : 8 + lane < 16))))
  exact ⟨sourceStart, congrArg BitVec.toNat sourceEnd, outputStart, congrArg BitVec.toNat outputEnd⟩

theorem restricted_entry {initial : State} (entry : CallEntry initial) : CallEntry (restrictedState initial) := by
  have coords := restricted_coordinates initial
  obtain ⟨source, sourceSizeEq, output, outputSizeEq⟩ := coords
  refine ⟨entry.running, ?_, entry.codeExtent, entry.sourceSpanAligned, entry.outputSpanAligned,
    entry.sourceSpanExtent, entry.outputSpanExtent, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    entry.stackAligned, entry.linkAligned, ?_, entry.linkOutside⟩
  · intro index valid
    obtain ⟨aligned, _, bytes⟩ := entry.image index valid
    refine ⟨aligned, restricted_canExec initial _ _ (fun lane laneIn => .inl (address_window initial valid laneIn)), ?_⟩
    rw [← bytes]
    have word := readSized_eq_of_lanes (small := restrictedMemory initial) (big := initial.mem)
      (base := initial.pc + BitVec.ofNat 64 (4 * index)) .W32 false
      (fun lane laneIn => restricted_contents initial _ (.inr (.inl (address_window initial valid laneIn))))
    apply BitVec.eq_of_toNat_eq
    have numeric := congrArg BitVec.toNat word
    simpa [restrictedState, Memory.readSized, BitVec.toNat_setWidth_of_le (by decide : 32 ≤ 64)] using numeric
  · exact restricted_input_canRead (sourceSpan initial) 16
      (fun lane valid => .inl ⟨lane, valid, rfl⟩)
      (fun lane valid inside => entry.outputSeparate _ inside (.inr (.inl ⟨lane, valid, rfl⟩)))
  · exact restricted_input_canRead (outputSpan initial) 16
      (fun lane valid => .inr (.inl ⟨lane, valid, rfl⟩))
      (fun lane valid inside => entry.outputSeparate _ inside (.inr (.inr (.inl ⟨lane, valid, rfl⟩))))
  · rw [source, sourceSizeEq]
    exact entry.sourceExtent
  · rw [output, outputSizeEq]
    exact entry.outputExtent
  · rw [source, sourceSizeEq]
    exact restricted_input_canRead _ _
      (fun lane valid => .inr (.inr ⟨lane, valid, rfl⟩))
      (fun lane valid inside => entry.outputSeparate _ inside (.inr (.inr (.inr ⟨lane, valid, rfl⟩))))
  · rw [output, outputSizeEq]
    exact (perm_bytes _ _ _ _).mpr (fun lane valid => (restricted_read _ _).mpr (.inr ⟨lane, valid, rfl⟩))
  · rw [output, outputSizeEq]
    refine (perm_bytes _ _ _ _).mpr (fun lane valid => ?_)
    have writable : OutputByte initial (outputBase initial + BitVec.ofNat 64 lane) := ⟨lane, valid, rfl⟩
    have noExec := output_not_executable entry writable
    have blocked : ((restrictedMemory initial).perm (outputBase initial + BitVec.ofNat 64 lane)).x = false := by
      exact Bool.eq_false_iff.mpr (fun h => noExec ((restricted_exec _ _).mp h))
    change (((restrictedMemory initial).perm _).w && !((restrictedMemory initial).perm _).x) = true
    rw [(restricted_write _ _).mpr writable, blocked]
    rfl
  · intro address owned
    have original : OutputByte initial address := by simpa only [OutputByte, output, outputSizeEq] using owned
    simpa only [CodeByte, show (restrictedState initial).pc = initial.pc from rfl, SourceHeaderByte, OutputHeaderByte, SourceByte, source, sourceSizeEq,
      show sourceSpan (restrictedState initial) = sourceSpan initial from rfl,
      show outputSpan (restrictedState initial) = outputSpan initial from rfl] using entry.outputSeparate address original
  · exact restricted_canExec initial _ _ (fun lane valid => .inr ⟨lane, valid, rfl⟩)

end Snappy.UncompressBlock.ARM64

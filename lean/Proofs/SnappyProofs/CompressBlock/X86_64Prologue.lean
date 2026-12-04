import SnappyProofs.CompressBlock.X86_64AfterSaves
import SnappyProofs.CompressBlock.X86_64LoadInput
import SnappyProofs.CompressBlock.X86_64StackFrame

namespace Snappy.CompressBlock.X86_64

open X86

def sourceBase (s : Cpu) : Val := s.mem.readSize .q s.regs.rdi
def sourceLength (s : Cpu) : Val := s.mem.readSize .q (s.regs.rdi + 8#64)
def outputBase (s : Cpu) : Val := s.mem.readSize .q s.regs.rdx

structure DescriptorSeparate (s : Cpu) : Prop where
  first : ∀ i < 8, ¬stackPrivate s (s.regs.rdi + BitVec.ofNat 64 i)
  second : ∀ i < 8, ¬stackPrivate s (s.regs.rdi + 8#64 + BitVec.ofNat 64 i)
  cursor : ∀ i < 8, ¬stackPrivate s (s.regs.rdx + BitVec.ofNat 64 i)

theorem stack_spill {s : Cpu} {location : Val} :
    ContainsByte (s.regs.rsp - 56#64) 8 location → stackPrivate s location := by
  rintro ⟨i, hi, eq⟩
  exact ⟨i, by omega, eq⟩

structure PrologueState (entry body : Cpu) : Prop where
  sp : body.regs.rsp = entry.regs.rsp - 56#64
  source : body.regs.r8 = sourceBase entry
  count : body.regs.r9 = sourceLength entry
  output : body.regs.r10 = outputBase entry
  table : body.regs.rsi = entry.regs.rsi
  cursor : body.mem.readSize .q body.regs.rsp = entry.regs.rdx
  memory : ∀ address, ¬stackPrivate entry address → body.mem.read address = entry.mem.read address
  written : body.mem =
    (saveWords entry.mem (callSaveWords entry)).writeSize .q (entry.regs.rsp - 56#64) entry.regs.rdx

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
/-- The linked prologue saves the caller's registers, records the cursor
descriptor, and loads the original span and output pointer. -/
theorem prepare_compress_call {s : Cpu} {base : Val} (image : ImageLoaded base s.mem)
    (pc : s.rip = base) (live : s.ms = none) (stackCode : StackCodeSeparate base s.regs.rsp)
    (descriptors : DescriptorSeparate s) :
    ∃ t trace, Prefix base s t 11 trace ∧ t.rip = base + 28#64 ∧ t.ms = none ∧
      ImageLoaded base t.mem ∧ PrologueState s t ∧
      DataTrace (DescriptorReadByte s.regs.rdi s.regs.rdx) (SavedStackByte s.regs.rsp) trace ∧
      (∀ known : Val → Prop, (∀ loc, SavedStackByte s.regs.rsp loc → ¬known loc) →
        (∀ loc, DescriptorReadByte s.regs.rdi s.regs.rdx loc → known loc) →
        ∃ learned, ScopedPrefix base known s t 11 trace learned ∧
          (∀ loc, known loc → learned loc) ∧
          (∀ loc, ContainsByte (s.regs.rsp - 56#64) 8 loc → learned loc)) ∧
      (∀ loc, SavedStackByte s.regs.rsp loc → WrittenBytes trace loc) := by
  let a := saveBankState s
  obtain ⟨first, saved, aImage, aPC, aSP, aLive, savedTrace, savesScope, savedCoverage⟩ := save_registers pc live image stackCode
  have aSource : a.regs.rdi = s.regs.rdi := by simp only [a, saveBankState, pushState, Regs.set]
  have aCursor : a.regs.rdx = s.regs.rdx := by simp only [a, saveBankState, pushState, Regs.set]
  have aTable : a.regs.rsi = s.regs.rsi := by simp only [a, saveBankState, pushState, Regs.set]
  have firstSafe : ∀ i < 8, ¬ContainsByte (s.regs.rsp - 56#64) 8 (a.regs.rdi + BitVec.ofNat 64 i) := by
    rw [aSource]
    exact fun i hi hit => descriptors.first i hi (stack_spill hit)
  have secondSafe : ∀ i < 8, ¬ContainsByte (s.regs.rsp - 56#64) 8 (a.regs.rdi + 8#64 + BitVec.ofNat 64 i) := by
    rw [aSource]
    exact fun i hi hit => descriptors.second i hi (stack_spill hit)
  have cursorSafe : ∀ i < 8, ¬ContainsByte (s.regs.rsp - 56#64) 8 (a.regs.rdx + BitVec.ofNat 64 i) := by
    rw [aCursor]
    exact fun i hi hit => descriptors.cursor i hi (stack_spill hit)
  obtain ⟨t, second, loaded, tImage, tPC, tLive, tSP, tMem, tSource, tLength, tCursor, tTable, loadedTrace, spillWritten⟩ :=
    load_input (s := a) (stack := s.regs.rsp) aImage stackCode aLive aPC aSP firstSafe secondSafe cursorSafe
  rw [aCursor] at tMem
  rw [aSource, aCursor] at loadedTrace
  refine ⟨t, first ++ second, saved.append loaded, tPC, tLive, tImage, ?_, ?_, ?_, ?_⟩
  · refine ⟨tSP, ?_, ?_, ?_, tTable.trans aTable, ?_, ?_, ?_⟩

    · rw [tSource, aSource, saves_preserve_word _ _ descriptors.first]
      rfl
    · rw [tLength, aSource, saves_preserve_word _ _ descriptors.second]
      rfl
    · rw [tCursor, aCursor, saves_preserve_word _ _ descriptors.cursor]
      rfl
    · rw [tSP, tMem, read_saved_word]
    · intro address outside
      rw [tMem]
      have unmodified := preserve_read_outside_writeN a.mem (s.regs.rsp - 56#64) address s.regs.rdx 8
        (fun hit => outside (stack_spill hit))
      exact unmodified.trans (saves_only_stack _ _ outside)
    · rw [tMem, savedMemory]
  · exact (savedTrace.weaken (fun _ impossible => impossible.elim) (fun _ given => given)).append loadedTrace
  · intro known apart descriptorsKnown
    have savePart := savesScope known apart
    have loadPart := loaded.scope_past_saves ⟨10, by decide, by decide, aPC⟩ loadedTrace descriptorsKnown
    exact ⟨KnownAfter known second, savePart.append loadPart, fun _ present => .inl present,
      fun loc initialized => .inr (spillWritten loc initialized)⟩
  · rintro loc ⟨i, bound, equal⟩
    apply WrittenBytes.append.mpr
    by_cases spill : i < 8
    · exact .inr (spillWritten loc ⟨i, spill, equal⟩)
    · apply Or.inl
      apply savedCoverage loc
      refine ⟨i - 8, by omega, ?_⟩
      rw [equal]
      have off : BitVec.ofNat 64 i = 8#64 + BitVec.ofNat 64 (i - 8) := by
        change BitVec.ofNat 64 i = BitVec.ofNat 64 8 + _
        rw [BitVec.ofNat_add_ofNat, Nat.add_sub_of_le (by omega : 8 ≤ i)]
      rw [off, ← BitVec.add_assoc]
      have stack : s.regs.rsp - 56#64 + 8#64 = s.regs.rsp - 48#64 := by bv_omega
      rw [stack]

end Snappy.CompressBlock.X86_64

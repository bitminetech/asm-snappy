import SnappyProofs.FrameCompress.X86_64IterationMemory
import SnappyProofs.FrameCompress.X86_64Refusal
import SnappyProofs.FrameCompress.X86_64Publish
import SnappyProofs.FrameCompress.X86_64Identifier

namespace Snappy.FrameCompress.X86_64
open X86
open Snappy.ReadLength.X86_64 (Access)
open Snappy.CompressBlock.X86_64 (ContainsByte Extent saveBankState saves_preserve_word)

def savedBank (s : Invocation) : Extent := slice s.place.stack 104 48
def savedByte (s : Invocation) (a : Val) : Prop :=
  (savedBank s).contains a ∨ s.place.returnSlot.contains a

theorem savedBank_shape (s : Invocation) :
    savedBank s = ⟨s.place.entryStack - 48#64, 48⟩ := by
  unfold savedBank slice Placement.stack
  congr 1
  bv_omega

theorem saved_bank_apart {s : Invocation} (entry : Entry s) {a : Val}
    (saved : savedByte s a) : ¬workRegion s a ∧ ¬s.place.output.contains a := by
  obtain bank | link := saved
  · have full : s.place.stack.contains a := slice_contains (by change 104 + 48 ≤ 152; decide) bank
    have stack := entry.mapped s.place.stack (by simp)
    refine ⟨?_, entry.separatedStack s.place.output (by simp) _ full⟩
    rintro (scratch | work)
    · exact entry.separatedStack s.place.workspace (by simp) _ full scratch
    · exact slice_disjoint (by change 104 + 48 ≤ 152; decide) stack (by decide : 0 + 104 ≤ 104) _ work bank
  · exact ⟨fun work => (IterationDone.borrowed (cursor := 0) (size := 0) entry s.place.returnSlot
      (by simp [Placement.borrowed]) (by simp) _ link).1 work,
      fun out => entry.separatedTarget s.place.returnSlot (by simp [Placement.borrowed]) _ out link⟩

def SavedAt (s : Invocation) (cpu : Cpu) : Prop :=
  ∀ a, savedByte s a → cpu.mem.read a = (saveBankState s.cpu).mem.read a

theorem SuccessfulStart.saved {s : Invocation} {before after : Cpu}
    (entry : Entry s) (p : PrefixResult s before) (setup : SuccessfulStart s before after) : SavedAt s after := by
  intro a saved
  have outside := (saved_bank_apart entry saved).2
  have apartOutput {offset bytes : Nat} (width : offset + bytes ≤ s.place.outputCapacity) :
      ¬ContainsByte (targetAt s offset) bytes a :=
    fun h => outside (slice_contains (by change _ ≤ max s.place.outputCapacity 8; omega) (h : (slice s.place.output offset bytes).contains a))
  have availability : 34 ≤ s.place.outputCapacity := by
    have fit := setup.loop.room
    have min : 10 ≤ SnappyReference.frameBound (remaining s 0) := by
      unfold SnappyReference.frameBound
      change 10 ≤ 10 + _ + _
      omega
    omega
  have one := apartOutput (offset := 24) (bytes := 8) (by omega)
  have two := apartOutput (offset := 32) (bytes := 2) (by omega)
  rw [setup.initialized.mem, identifierMemory, p.output]
  change ((before.mem.writeN (targetAt s 24) _ 8).writeN (targetAt s 32) _ 2).read a = _
  rw [Snappy.CompressBlock.X86_64.preserve_read_outside_writeN _ _ _ _ _ two,
    Snappy.CompressBlock.X86_64.preserve_read_outside_writeN _ _ _ _ _ one, p.mem]

theorem LoopDone.saved {s : Invocation} {before after : Cpu} {position cursor : Nat}
    {framed : List UInt8} {chunks : Nat} {trace : List Observation}
    (entry : Entry s) (started : SavedAt s before)
    (loop : LoopDone s before after position cursor framed chunks trace) : SavedAt s after := by
  intro a inside
  obtain ⟨outsideWork, outsideOutput⟩ := saved_bank_apart entry inside
  have away : ¬ContainsByte (targetAt s cursor) framed.length a := by
    intro hit
    have belongs : (slice s.place.output cursor framed.length).contains a := hit
    exact outsideOutput (slice_contains (by have := loop.capacity; change _ ≤ max s.place.outputCapacity 8; omega) belongs)
  exact (loop.unchanged a outsideWork away).trans (started a inside)

theorem ExitStorage {s : Invocation} {before after : Cpu}
    (entry : Entry s) (kept : SavedAt s before) (published : Published s.place.code before after)
    (out : before.regs.r14 = s.place.target) (room : 24 ≤ s.place.outputCapacity) :
    SavedAt s after := by
  intro a saved
  have notOutput := (saved_bank_apart entry saved).2
  have lane {i : Nat} (fits : i + 8 ≤ 24) : ¬ContainsByte (s.place.target + BitVec.ofNat 64 i) 8 a := by
    intro written
    have inSlice : (slice s.place.output i 8).contains a := written
    exact notOutput (slice_contains (by change _ ≤ max s.place.outputCapacity 8; omega) inSlice)
  rw [published.mem, publishedMemory, out]
  change ((before.mem.writeN (s.place.target + 8#64) 24#64 8).writeN
    (s.place.target + 16#64) (publishedLength before) 8).read a = _
  exact (Snappy.CompressBlock.X86_64.preserve_read_outside_writeN _ _ _ _ _ (lane (i := 16) (by decide))).trans
    ((Snappy.CompressBlock.X86_64.preserve_read_outside_writeN _ _ _ _ _ (lane (i := 8) (by decide))).trans (kept a saved))

theorem SavedAt.bank_word {s : Invocation} {cpu : Cpu} (entry : Entry s) (kept : SavedAt s cpu)
    {off : Nat} (fits : off + 8 ≤ 48) :
    cpu.mem.readSize .q (s.cpu.regs.rsp - 48#64 + BitVec.ofNat 64 off) =
      (saveBankState s.cpu).mem.readSize .q (s.cpu.regs.rsp - 48#64 + BitVec.ofNat 64 off) := by
  rw [entry.stack]
  apply Mem.readN_congr
  intro i hi
  change i < 8 at hi
  apply kept
  left
  rw [savedBank_shape]
  refine ⟨off + i, by change _ < 48; omega, ?_⟩
  rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat]

theorem SavedAt.return_word {s : Invocation} {cpu : Cpu} (entry : Entry s) (kept : SavedAt s cpu) :
    cpu.mem.readSize .q s.place.entryStack = s.place.caller := by
  have same : cpu.mem.readSize .q s.place.entryStack = (saveBankState s.cpu).mem.readSize .q s.place.entryStack := by
    apply Mem.readN_congr
    intro i hi
    exact kept _ (.inr ⟨i, hi, rfl⟩)
  rw [same, ← entry.stack, saves_preserve_word, entry.stack, entry.returnWord]
  intro i hi ⟨j, hj, bad⟩
  bv_omega

end Snappy.FrameCompress.X86_64

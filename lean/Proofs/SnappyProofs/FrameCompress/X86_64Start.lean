import SnappyProofs.FrameCompress.X86_64Loop
import SnappyProofs.FrameCompress.X86_64Prefix
import SnappyProofs.FrameCompress.X86_64Stream
import SnappyProofs.FrameCompress.X86_64ImagePreservation

namespace Snappy.FrameCompress.X86_64
open X86
open Snappy.ReadLength.X86_64 (Access)
open Snappy.CompressBlock.X86_64 (ContainsByte WriteSpan saveBankState saves_only_stack stackPrivate)

private theorem bank_in_frame {s : Invocation} (entry : Entry s) {a : Val}
    (saved : stackPrivate s.cpu a) : s.place.stack.contains a := by
  obtain ⟨i, hi, addr⟩ := saved
  change i < 56 at hi
  change a = s.cpu.regs.rsp - 56#64 + BitVec.ofNat 64 i at addr
  refine ⟨96 + i, by change _ < 152; omega, ?_⟩
  change a = s.place.entryStack - 152#64 + BitVec.ofNat 64 (96 + i)
  rw [addr, entry.stack, BitVec.ofNat_add, ← BitVec.add_assoc]
  have offset (sp : Val) : sp - 152#64 + 96#64 = sp - 56#64 := by bv_omega
  exact congrArg (fun a : Val => a + BitVec.ofNat 64 i) (offset s.place.entryStack).symm

def startWritable (s : Invocation) (a : Val) : Prop :=
  s.place.stack.contains a ∨ ContainsByte (targetAt s 24) 10 a

private theorem stream_scope {s : Invocation} {before after : Cpu} (entry : Entry s)
    (prepared : PrefixResult s before) (started : Started s.place.code before after) :
    CellsOutside s.cpu.mem after.mem (startWritable s) := by
  have front : CellsOutside s.cpu.mem before.mem (startWritable s) := by
    rw [prepared.mem]
    exact fun a outside => saves_only_stack _ _ (fun hit => outside (.inl (bank_in_frame entry hit)))
  have first (a : Val) (hit : ContainsByte (before.regs.r14 + 24#64) 8 a) : startWritable s a := by
    rw [prepared.output] at hit
    obtain ⟨i, hi, eq⟩ := hit
    exact .inr ⟨i, by omega, eq⟩
  have second (a : Val) (hit : ContainsByte (before.regs.r14 + 32#64) 2 a) : startWritable s a := by
    rw [prepared.output] at hit
    obtain ⟨i, hi, eq⟩ := hit
    refine .inr ⟨8 + i, by omega, ?_⟩
    change a = s.place.target + BitVec.ofNat 64 24 + BitVec.ofNat 64 (8 + i)
    rw [BitVec.ofNat_add, ← BitVec.add_assoc]
    change a = s.place.target + 24#64 + 8#64 + BitVec.ofNat 64 i
    rw [BitVec.add_assoc s.place.target 24#64 8#64]
    exact eq
  rw [started.mem, identifierMemory]
  exact front.trans ((CellsOutside.store (width := .q) (value := 0x50614e73000006ff#64) first).trans
    (CellsOutside.store (width := .w) (value := 0x5970#64) second))

structure SuccessfulStart (s : Invocation) (before after : Cpu) : Prop where
  loop : LoopReady s after 0 34
  initialized : Started s.place.code before after
  scope : CellsOutside s.cpu.mem after.mem (startWritable s)

theorem replay_success_start {s : Invocation} {before : Cpu} (entry : Entry s)
    (prepared : PrefixResult s before) (okay : ¬refuses s.place) :
    ∃ finish, LocalPath s.place.code before finish (streamTrace s.place.code s.place.target) ∧
      SuccessfulStart s before finish := by
  have need := not_or.mp okay
  have outCapacity : 24 + SnappyReference.frameBound s.place.input.size ≤ s.place.outputCapacity := Nat.le_of_not_gt need.2
  have headerLength : 10 ≤ SnappyReference.frameBound s.place.input.size := by
    unfold SnappyReference.frameBound
    change 10 ≤ 10 + s.place.input.size + _
    omega
  have cap : 34 ≤ s.place.outputCapacity := by omega
  have pc : before.rip = s.place.code + 85#64 := by simpa only [okay, ite_false] using prepared.pc
  have away : ∀ i < 478, ∀ j < 34,
      s.place.code + BitVec.ofNat 64 i ≠ s.place.target + BitVec.ofNat 64 j := by
    intro i hi j hj h
    have output : s.place.output.contains (s.place.target + BitVec.ofNat 64 j) :=
      ⟨j, by change _ < max s.place.outputCapacity 8; omega, rfl⟩
    exact entry.separatedTarget s.place.wrapper (by simp [Placement.borrowed, Placement.codeRegions]) _
      output ⟨i, hi, h.symm⟩
  have front : ∀ i < 478, ¬ContainsByte (before.regs.r14 + 24#64) 8 (s.place.code + BitVec.ofNat 64 i) := by
    intro i hi ⟨j, hj, eq⟩
    rw [prepared.output, show (24#64 : Val) = BitVec.ofNat 64 24 by decide, BitVec.add_assoc, BitVec.ofNat_add_ofNat] at eq
    exact away i hi _ (by omega) eq
  have tail : ∀ i < 478, ¬ContainsByte (before.regs.r14 + 32#64) 2 (s.place.code + BitVec.ofNat 64 i) := by
    intro i hi ⟨j, hj, eq⟩
    rw [prepared.output, show (32#64 : Val) = BitVec.ofNat 64 32 by decide, BitVec.add_assoc, BitVec.ofNat_add_ofNat] at eq
    exact away i hi _ (by omega) eq
  obtain ⟨finish, path, started⟩ := replay_identifier prepared.loaded pc prepared.live front tail
  have pure := stream_scope entry prepared started
  have protection (r : Snappy.CompressBlock.X86_64.Extent) (borrowed : r ∈ s.place.borrowed)
      (a : Val) (hit : r.contains a) : ¬startWritable s a := by
    rintro (stack | dest)
    · exact entry.separatedStack r (List.mem_append_left _ borrowed) a stack hit
    · obtain ⟨i, hi, eq⟩ := dest
      rw [target_add] at eq
      have out : s.place.output.contains a := ⟨24 + i, by change _ < max s.place.outputCapacity 8; omega, eq⟩
      exact entry.separatedTarget r borrowed a out hit
  have tool (r : GPR) (outside : r ≠ .rax) (out : r ≠ .rbp) (index : r ≠ .r15) :
      finish.regs.get r = before.regs.get r := by
    rw [started.regs, Regs.get_set_ne _ _ _ _ index.symm, Regs.get_set_ne _ _ _ _ out.symm,
      Regs.get_set_ne _ _ _ _ outside.symm]
  rw [prepared.output] at path
  refine ⟨finish, path, ⟨⟨started.pc, started.live, ?_, ?_, ?_, ?_, ?_, ?_, ?_, started.image, ?_, ?_, ?_,
    Nat.le_of_not_gt need.1, by omega, ?_⟩, started, pure⟩⟩
  · exact (tool .rsp (by decide) (by decide) (by decide)).trans prepared.sp
  · exact (tool .rbx (by decide) (by decide) (by decide)).trans prepared.source
  · rw [show finish.regs.r12 = before.regs.r12 from tool .r12 (by decide) (by decide) (by decide),
      prepared.count, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := entry.source_length; omega)]
  · rw [started.regs]
    rfl
  · exact (tool .r14 (by decide) (by decide) (by decide)).trans prepared.output
  · rw [started.regs]
    change before.regs.r14 + 34#64 = _
    rw [prepared.output]
    rfl
  · exact (tool .r13 (by decide) (by decide) (by decide)).trans prepared.scratch
  · exact pure.checksum entry.checksumImage
      (protection s.place.checksum (by simp [Placement.borrowed, Placement.codeRegions]))
      (protection s.place.table (by simp [Placement.borrowed]))
  · exact pure.encoder entry.encoderImage
      (protection s.place.encoder (by simp [Placement.borrowed, Placement.codeRegions]))
  · exact pure.payload entry.data (protection s.place.payload (by simp [Placement.borrowed]))
  · unfold remaining
    rw [Nat.sub_zero]
    omega

end Snappy.FrameCompress.X86_64

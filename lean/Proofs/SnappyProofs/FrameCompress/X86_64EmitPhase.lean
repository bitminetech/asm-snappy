import SnappyProofs.FrameCompress.X86_64Choose
import SnappyProofs.FrameCompress.X86_64Slices

namespace Snappy.FrameCompress.X86_64
open X86
open Snappy.ReadLength.X86_64 (Access)
open Snappy.CompressBlock.X86_64 (ContainsByte Extent WriteSpan)

structure EmitReady (s : Invocation) (cpu : Cpu) (data : ByteArray) (encoded : List UInt8)
    (position cursor : Nat) : Prop where
  choice : ChoiceInput s.place.code cpu data encoded
  rawStart : cpu.regs.rbx + cpu.regs.r15 = s.place.source + BitVec.ofNat 64 position
  compressStart : payloadBase cpu = preambleAt s.place
  capacity : 109272 ≤ s.place.scratchCapacity
  size : position + data.toList.length ≤ s.place.input.size
  output : cpu.regs.rbp = s.place.target + BitVec.ofNat 64 cursor
  outputFits : cursor + 8 + data.toList.length ≤ s.place.outputCapacity

def emitTrace (base : Val) (before selected : Cpu) (kind : CopyKind) (width : Nat) : List (List Access) :=
  selectTrace base before.regs.rsp ++ packetHeaderTrace base selected kind ++
    copyTrace base (payloadSource selected kind) (selected.regs.rbp + 8#64) kind width

theorem choosePayload_fits (source compressed : List UInt8) :
    (choosePayload (chooseKind source.length compressed.length) source compressed).length ≤ source.length := by
  unfold chooseKind
  split <;> simp [choosePayload] <;> omega

theorem replay_emit_phase {s : Invocation} {cpu : Cpu} {data : ByteArray} {encoded : List UInt8}
    {position cursor : Nat} (entry : Entry s) (prop : EmitReady s cpu data encoded position cursor) :
    ∃ selected finish,
      LocalPath s.place.code cpu finish
        (emitTrace s.place.code cpu selected (chooseKind data.toList.length encoded.length)
          (choosePayload (chooseKind data.toList.length encoded.length) data.toList encoded).length) ∧
      Chosen s.place.code cpu selected data encoded ∧
      PacketDone s.place.code selected finish (chooseKind data.toList.length encoded.length)
        data.toList (choosePayload (chooseKind data.toList.length encoded.length) data.toList encoded) := by
  obtain ⟨selected, selectPath, chosen⟩ := replay_choice prop.choice
  let kind := chooseKind data.toList.length encoded.length
  let payload := choosePayload kind data.toList encoded
  have fits : payload.length ≤ data.toList.length := choosePayload_fits ..
  have look := prop.choice.maximum
  have small : payload.length + 4 < 2 ^ 24 := by omega
  have start : selected.regs.rbp = s.place.target + BitVec.ofNat 64 cursor :=
    (chosen.replay.kept .rbp (by decide) (by decide) (by decide) (by decide)).trans prop.output
  have output (j : Nat) (hi : j < 8 + payload.length) :
      s.place.output.contains (selected.regs.rbp + BitVec.ofNat 64 j) := by
    rw [start, BitVec.add_assoc, BitVec.ofNat_add_ofNat]
    have cap := prop.outputFits
    exact ⟨cursor + j, by change _ < max s.place.outputCapacity 8; omega, rfl⟩
  have input (i : Nat) (hi : i < payload.length) :
      s.place.payload.contains (payloadSource selected kind + BitVec.ofNat 64 i) ∨
      s.place.workspace.contains (payloadSource selected kind + BitVec.ofNat 64 i) := by
    unfold payloadSource
    unfold kind
    split
    · right
      change s.place.workspace.contains (selected.regs.rsi + BitVec.ofNat 64 i)
      rw [chosen.replay.scratch, prop.compressStart, preambleAt, BitVec.add_assoc, BitVec.ofNat_add_ofNat]
      have work := prop.capacity
      refine ⟨32776 + i, by change _ < max s.place.scratchCapacity 8; omega, rfl⟩
    · left
      change s.place.payload.contains (selected.regs.rbx + selected.regs.r15 + BitVec.ofNat 64 i)
      have bx : selected.regs.rbx = cpu.regs.rbx :=
        chosen.replay.kept .rbx (by decide) (by decide) (by decide) (by decide)
      have off : selected.regs.r15 = cpu.regs.r15 :=
        chosen.replay.kept .r15 (by decide) (by decide) (by decide) (by decide)
      rw [bx, off, prop.rawStart, BitVec.add_assoc, BitVec.ofNat_add_ofNat]
      have room := prop.size
      exact ⟨position + i, by change _ < s.place.input.size; omega, rfl⟩
  have safe : PacketReady s.place.code selected kind data payload := by
    refine ⟨chosen.pc, chosen.replay.live, chosen.replay.memory.symm ▸ prop.choice.image,
      chosen.keptCount, small, chosen.mask, chosen.payload,
      ?_, ?_, ?_, ?_, ?_⟩
    · intro i hi j hj alias
      rcases input i hi with source | scratch
      · exact entry.separatedTarget s.place.payload (by simp [Placement.borrowed]) _ (output j hj) (alias ▸ source)
      · exact entry.separatedScratch s.place.output (by simp) _ scratch (alias.symm ▸ output j hj)
    · intro off ho i hi collision
      exact entry.separatedTarget s.place.wrapper (by simp [Placement.borrowed, Placement.codeRegions]) _
        (output i hi) ⟨off, ho, collision.symm⟩
    · exact entry.code_target (region := s.place.wrapper) (by simp [Placement.codeRegions])
        (i := kind.wordTop) (by cases kind <;> change _ < 478 <;> decide)
    · exact entry.code_target (region := s.place.wrapper) (by simp [Placement.codeRegions])
        (i := kind.tailTop) (by cases kind <;> change _ < 478 <;> decide)
    · exact entry.code_target (region := s.place.wrapper) (by simp [Placement.codeRegions])
        (i := kind.copyDone) (by cases kind <;> change _ < 478 <;> decide)
  obtain ⟨finish, copyPath, done⟩ := replay_packet safe
  exact ⟨selected, finish, by simpa only [emitTrace, List.append_assoc] using selectPath.append copyPath,
    chosen, done⟩

end Snappy.FrameCompress.X86_64

import SnappyProofs.FrameCompress.X86_64PreambleEntry
import SnappyProofs.FrameCompress.X86_64PreambleMemory
import SnappyProofs.FrameCompress.X86_64EncoderSetup

namespace Snappy.FrameCompress.X86_64

open X86
open Snappy.CompressBlock.X86_64 (Extent ContainsByte WriteSpan)
open Snappy.ReadLength.X86_64 (Access)

structure AfterChecksum (s : Invocation) (cpu : Cpu) (start count : Nat) : Prop where
  pc : cpu.rip = s.place.code + 169#64
  live : cpu.ms = none
  stack : cpu.regs.rsp = s.place.localBase
  scratch : cpu.regs.r13 = s.place.scratch
  wrapper : ImageLoaded s.place.code cpu.mem
  encoder : Snappy.CompressBlock.X86_64.ImageLoaded (blockBase s.place.code) cpu.mem
  startWord : cpu.mem.readSize .q s.place.localBase = s.place.source + BitVec.ofNat 64 start
  sizeWord : (cpu.mem.readSize .q (s.place.localBase + 8#64)).toNat = count
  sourceBytes : ∀ i b, s.place.input.toList[i]? = some b →
    cpu.mem.read (s.place.source + BitVec.ofNat 64 i) = b.toBitVec
  chunkBound : count ≤ 65536
  inputBound : start + count ≤ s.place.input.size
  scratchBound : 109272 ≤ s.place.scratchCapacity

def preambleAt (p : Placement) : Val := p.scratch + BitVec.ofNat 64 blockOffset

structure PreambleResult (s : Invocation) (before after : Cpu) (start count : Nat) : Prop where
  ready : BeforeEncoder s after start count (Snappy.FrameCompress.preamble count).length
  pc : after.rip = s.place.code + 215#64
  live : after.ms = none
  image : ImageLoaded s.place.code after.mem
  written : WriteSpan before.mem after.mem (preambleAt s.place) (Snappy.FrameCompress.preamble count)
  kept : ∀ r : GPR, r ≠ .rax → r ≠ .rdx → r ≠ .rdi → after.regs.get r = before.regs.get r

private theorem preamble_slice {s : Invocation} {a : Val} {size : Nat}
    (enough : 109272 ≤ s.place.scratchCapacity) (tiny : size ≤ 3)
    (hit : ContainsByte (preambleAt s.place) size a) : s.place.workspace.contains a := by
  have body : (slice s.place.workspace blockOffset size).contains a := hit
  apply slice_contains _ body
  change blockOffset + size ≤ max s.place.scratchCapacity 8
  unfold blockOffset
  omega

theorem replay_chunk_preamble {s : Invocation} {before : Cpu} {start count : Nat}
    (entry : Entry s) (ready : AfterChecksum s before start count) :
    ∃ finish, LocalPath s.place.code before finish
      (preambleEntryTrace s.place.code s.place.localBase ++ varintTrace s.place.code (preambleAt s.place) count 3) ∧
      PreambleResult s before finish start count := by
  obtain ⟨state, enter, pc, live, memory, regs⟩ :=
    replay_preamble_entry ready.wrapper ready.pc ready.live
  have work : state.regs.rdi = preambleAt s.place := by
    rw [regs]
    change before.regs.r13 + BitVec.ofNat 64 blockOffset = _
    rw [ready.scratch]
    rfl
  have amount : state.regs.rax.toNat = count := by
    rw [regs]
    change (before.mem.readSize .q (before.regs.rsp + 8#64)).toNat = _
    rw [ready.stack, ready.sizeWord]
  have loaded : ImageLoaded s.place.code state.mem := memory.symm ▸ ready.wrapper
  have headTarget : canonical (s.place.code + 181#64) = true :=
    entry.code_target (region := s.place.wrapper) (by simp [Placement.codeRegions]) (i := 181) (by change 181 < 478; decide)
  have lastTarget : canonical (s.place.code + 210#64) = true :=
    entry.code_target (region := s.place.wrapper) (by simp [Placement.codeRegions]) (i := 210) (by change 210 < 478; decide)
  have away : ∀ off < 478, ∀ i < 3,
      s.place.code + BitVec.ofNat 64 off ≠ state.regs.rdi + BitVec.ofNat 64 i := by
    intro off hoff i hi collision
    have code : s.place.wrapper.contains (s.place.code + BitVec.ofNat 64 off) := ⟨off, hoff, rfl⟩
    have written : ContainsByte (preambleAt s.place) 3 (s.place.code + BitVec.ofNat 64 off) :=
      ⟨i, hi, collision.trans (congrArg (· + BitVec.ofNat 64 i) work)⟩
    exact entry.separatedScratch s.place.wrapper (by simp [Placement.borrowed, Placement.codeRegions]) _
      (preamble_slice ready.scratchBound (Nat.le_refl 3) written) code
  have fits : state.regs.rax.toNat < 128 ^ 3 := by rw [amount]; have := ready.chunkBound; omega
  obtain ⟨finish, loopPath, done⟩ :=
    replay_varint_loop 3 fits (by decide) loaded pc live headTarget lastTarget away
  have bytes := done.preamble amount ready.chunkBound
  rw [memory, work] at bytes
  have size := Snappy.FrameCompress.preamble_size count ready.chunkBound
  have workspaceFrame {a : Val} (separate : ¬s.place.workspace.contains a) :
      finish.mem.read a = before.mem.read a :=
    bytes.outside a (fun hit => separate (preamble_slice ready.scratchBound size hit))
  have stackFrame {a : Val} (inside : s.place.stack.contains a) :
      finish.mem.read a = before.mem.read a :=
    workspaceFrame (entry.separatedStack s.place.workspace (by simp) _ inside)
  have offset_read {off : Nat} (fits : 64 + off + 8 ≤ 152) :
      finish.mem.readSize .q (s.place.localBase + BitVec.ofNat 64 off) =
        before.mem.readSize .q (s.place.localBase + BitVec.ofNat 64 off) := by
    apply Mem.readN_congr
    intro i hi
    change i < 8 at hi
    have localBase : s.place.localBase = s.place.stack.base + BitVec.ofNat 64 64 := (local_slice (s := s)).symm
    apply stackFrame
    refine ⟨64 + off + i, by change _ < 152; omega, ?_⟩
    simp only [localBase, BitVec.add_assoc, BitVec.ofNat_add_ofNat]
  have code : Snappy.CompressBlock.X86_64.ImageLoaded (blockBase s.place.code) finish.mem := by
    intro site member
    refine Eq.trans ?_ (ready.encoder site member)
    unfold Snappy.CompressBlock.X86_64.Site.bytesAt
    apply List.map_congr_left
    intro i inside
    have byte := List.mem_range.mp inside
    have bounded := Snappy.CompressBlock.X86_64.siteBound member
    rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat]
    apply congrArg UInt8.ofBitVec
    apply workspaceFrame
    intro written
    exact entry.separatedScratch s.place.encoder (by simp [Placement.borrowed, Placement.codeRegions]) _
      written ⟨site.offset + i, by change _ < 864; omega, rfl⟩
  refine ⟨finish, ?_, ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, code, ready.chunkBound, ready.inputBound, ready.scratchBound,
    by omega⟩, done.pc, done.live, done.loaded, bytes, ?_⟩⟩
  · rw [work, amount] at loopPath
    rw [ready.stack] at enter
    exact enter.append loopPath
  · have same := congrArg Regs.rsp regs
    simp only [Regs.set] at same
    exact (done.kept .rsp (by decide) (by decide) (by decide)).trans (same.trans ready.stack)
  · have same := congrArg Regs.r13 regs
    simp only [Regs.set] at same
    exact (done.kept .r13 (by decide) (by decide) (by decide)).trans (same.trans ready.scratch)
  · rw [done.pointer, work, amount, preambleAt, blockOffset, BitVec.add_assoc, BitVec.ofNat_add_ofNat]
    rfl
  · have preserved := offset_read (off := 0) (by decide)
    change finish.mem.readSize .q (s.place.localBase + 0#64) =
      before.mem.readSize .q (s.place.localBase + 0#64) at preserved
    simp only [BitVec.add_zero] at preserved
    rw [preserved, ready.startWord]
  · have preserved := offset_read (off := 8) (by decide)
    change finish.mem.readSize .q (s.place.localBase + 8#64) = _ at preserved
    rw [preserved, ready.sizeWord]
  · intro i byte member
    have length : s.place.input.toList.length = s.place.input.size := by
      rw [EthLib.Base.toList_eq_data_toList, Array.length_toList, ByteArray.size_data]
    have index : i < s.place.input.size := by
      obtain ⟨inside, _⟩ := List.getElem?_eq_some_iff.mp member
      omega
    have borrowed : s.place.payload.contains (s.place.source + BitVec.ofNat 64 i) := ⟨i, index, rfl⟩
    exact (workspaceFrame (fun hit => entry.separatedScratch s.place.payload (by simp [Placement.borrowed]) _
      hit borrowed)).trans (ready.sourceBytes i byte member)
  · intro r a b c
    refine (done.kept r a b c).trans ?_
    rw [regs, Regs.get_set_ne _ _ _ _ a.symm, Regs.get_set_ne _ _ _ _ c.symm]

end Snappy.FrameCompress.X86_64

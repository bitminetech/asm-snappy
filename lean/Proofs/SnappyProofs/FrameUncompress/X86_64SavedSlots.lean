import SnappyProofs.FrameUncompress.X86_64Exit
import SnappyProofs.FrameUncompress.X86_64ReaderSetup

namespace Snappy.FrameUncompress.X86_64

open X86
open Snappy.GetUncompressedLength.X86_64 (WordDisjoint readOtherWord readSize_writeSize_q)

def savedWords (start : Invocation) : List (Nat × Val) :=
  [⟨104, start.cpu.regs.rbx⟩,
    ⟨96, start.cpu.regs.rbp⟩,
    ⟨88, start.cpu.regs.r12⟩,
    ⟨80, start.cpu.regs.r13⟩,
    ⟨72, start.cpu.regs.r14⟩,
    ⟨64, start.cpu.regs.r15⟩]

def writeLocals (p : Placement) (m : Mem) (words : List (Nat × Val)) : Mem :=
  words.foldl (fun memory word => memory.writeSize .q (p.frameStart + BitVec.ofNat 64 word.1) word.2) m

set_option maxRecDepth 25000 in
set_option maxHeartbeats 8000000 in
theorem savedWordsMemory {start : Invocation} (entry : Entry start) :
    (savedBank start.cpu).mem = writeLocals start.place start.cpu.mem (savedWords start) := by
  let a := pushed start.cpu .rbx 1
  have aSP : a.regs.rsp = start.place.frameStart + 104#64 := by
    change start.cpu.regs.rsp - 8#64 = _
    rw [entry.stackArg]
    change start.place.frameStart + 112#64 - 8#64 = _
    bv_omega
  have aMem : a.mem =
      start.cpu.mem.writeSize .q (start.place.frameStart + 104#64) start.cpu.regs.rbx := by
    change start.cpu.mem.writeSize .q (start.cpu.regs.rsp - 8#64) start.cpu.regs.rbx = _
    rw [show start.cpu.regs.rsp - 8#64 = _ from aSP]
  let b := pushed a .rbp 1
  have bSP : b.regs.rsp = start.place.frameStart + 96#64 := by
    change a.regs.rsp - 8#64 = _
    rw [aSP]
    bv_omega
  have bMem : b.mem =
      a.mem.writeSize .q (start.place.frameStart + 96#64) start.cpu.regs.rbp := by
    change a.mem.writeSize .q (a.regs.rsp - 8#64) start.cpu.regs.rbp = _
    rw [show a.regs.rsp - 8#64 = _ from bSP]
  let c := pushed b .r12 2
  have cSP : c.regs.rsp = start.place.frameStart + 88#64 := by
    change b.regs.rsp - 8#64 = _
    rw [bSP]
    bv_omega
  have cMem : c.mem =
      b.mem.writeSize .q (start.place.frameStart + 88#64) start.cpu.regs.r12 := by
    change b.mem.writeSize .q (b.regs.rsp - 8#64) start.cpu.regs.r12 = _
    rw [show b.regs.rsp - 8#64 = _ from cSP]
  let d := pushed c .r13 2
  have dSP : d.regs.rsp = start.place.frameStart + 80#64 := by
    change c.regs.rsp - 8#64 = _
    rw [cSP]
    bv_omega
  have dMem : d.mem =
      c.mem.writeSize .q (start.place.frameStart + 80#64) start.cpu.regs.r13 := by
    change c.mem.writeSize .q (c.regs.rsp - 8#64) start.cpu.regs.r13 = _
    rw [show c.regs.rsp - 8#64 = _ from dSP]
  let e := pushed d .r14 2
  have eSP : e.regs.rsp = start.place.frameStart + 72#64 := by
    change d.regs.rsp - 8#64 = _
    rw [dSP]
    bv_omega
  have eMem : e.mem =
      d.mem.writeSize .q (start.place.frameStart + 72#64) start.cpu.regs.r14 := by
    change d.mem.writeSize .q (d.regs.rsp - 8#64) start.cpu.regs.r14 = _
    rw [show d.regs.rsp - 8#64 = _ from eSP]
  let f := pushed e .r15 2
  have fSP : f.regs.rsp = start.place.frameStart + 64#64 := by
    change e.regs.rsp - 8#64 = _
    rw [eSP]
    bv_omega
  have fMem : f.mem =
      e.mem.writeSize .q (start.place.frameStart + 64#64) start.cpu.regs.r15 := by
    change e.mem.writeSize .q (e.regs.rsp - 8#64) start.cpu.regs.r15 = _
    rw [show e.regs.rsp - 8#64 = _ from fSP]
  change f.mem = _
  rw [fMem, eMem, dMem, cMem, bMem, aMem]
  rfl

set_option maxRecDepth 25000 in
theorem initialSlots {start : Invocation} (entry : Entry start) : SaveSlots start (savedBank start.cpu).mem := by
  rw [savedWordsMemory entry]
  have apart (left right : Nat) (fitL : left + 8 ≤ 112) (fitR : right + 8 ≤ 112)
      (order : left + 8 ≤ right ∨ right + 8 ≤ left) :
      WordDisjoint (start.place.frameStart + BitVec.ofNat 64 left) (start.place.frameStart + BitVec.ofNat 64 right) :=
    localWordsDisjoint entry fitL fitR order
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [savedWords, writeLocals, List.foldl_cons, List.foldl_nil]
    rw [readSize_writeSize_q]
  · simp only [savedWords, writeLocals, List.foldl_cons, List.foldl_nil]
    rw [readOtherWord _ (apart 72 64 (by decide) (by decide) (by decide)),
      readSize_writeSize_q]
  · simp only [savedWords, writeLocals, List.foldl_cons, List.foldl_nil]
    rw [readOtherWord _ (apart 80 64 (by decide) (by decide) (by decide)),
      readOtherWord _ (apart 80 72 (by decide) (by decide) (by decide)),
      readSize_writeSize_q]
  · simp only [savedWords, writeLocals, List.foldl_cons, List.foldl_nil]
    rw [readOtherWord _ (apart 88 64 (by decide) (by decide) (by decide)),
      readOtherWord _ (apart 88 72 (by decide) (by decide) (by decide)),
      readOtherWord _ (apart 88 80 (by decide) (by decide) (by decide)),
      readSize_writeSize_q]
  · simp only [savedWords, writeLocals, List.foldl_cons, List.foldl_nil]
    rw [readOtherWord _ (apart 96 64 (by decide) (by decide) (by decide)),
      readOtherWord _ (apart 96 72 (by decide) (by decide) (by decide)),
      readOtherWord _ (apart 96 80 (by decide) (by decide) (by decide)),
      readOtherWord _ (apart 96 88 (by decide) (by decide) (by decide)),
      readSize_writeSize_q]
  · simp only [savedWords, writeLocals, List.foldl_cons, List.foldl_nil]
    rw [readOtherWord _ (apart 104 64 (by decide) (by decide) (by decide)),
      readOtherWord _ (apart 104 72 (by decide) (by decide) (by decide)),
      readOtherWord _ (apart 104 80 (by decide) (by decide) (by decide)),
      readOtherWord _ (apart 104 88 (by decide) (by decide) (by decide)),
      readOtherWord _ (apart 104 96 (by decide) (by decide) (by decide)),
      readSize_writeSize_q]

end Snappy.FrameUncompress.X86_64

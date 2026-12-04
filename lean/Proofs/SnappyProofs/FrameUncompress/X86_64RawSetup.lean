import SnappyProofs.FrameUncompress.X86_64LocalRows
import SnappyProofs.FrameUncompress.X86_64RawLoop

namespace Snappy.FrameUncompress.X86_64

open X86
open Snappy.ReadLength.X86_64 (Access)
open Snappy.GetUncompressedLength.X86_64 (readOtherWord readSize_writeSize_q)

set_option maxRecDepth 25000 in
private theorem setupRows :
    CheckedRow 235 ⟨.lea .q .rdx (indexed .r14 .rbp 24), 5⟩ ∧
    CheckedRow 240 (storeLocal 16 .rdx 5) ∧ CheckedRow 245 (storeLocal 24 .rdi 5) := by
  decide +kernel

def rawSetupEvents (p : Placement) : List (List Access) :=
  [fetchEvent p.code 235 5, localStoreEvent p 240 16 5, localStoreEvent p 245 24 5]

structure RawSetup (start : Invocation) (before final : Cpu) : Prop where
  pc : final.rip = start.place.code + 250#64
  live : final.ms = none
  cells : CellFrame start final.mem
  memory : final.mem = (before.mem.writeSize .q (start.place.frameStart + 24#64)
    final.regs.rdx).writeSize .q (start.place.frameStart + 32#64) before.regs.rdi
  dest : final.regs.rdx = before.regs.r14 + before.regs.rbp + 24#64
  keep : ∀ r : GPR, r ≠ .rdx → final.regs.get r = before.regs.get r
  pointerWord : final.mem.readSize .q (start.place.frameStart + 24#64) = final.regs.rdx
  lengthWord : final.mem.readSize .q (start.place.frameStart + 32#64) = before.regs.rdi

set_option maxRecDepth 25000 in
theorem replayRawSetup {start : Invocation} (entry : Entry start) {s : Cpu}
    (pc : s.rip = start.place.code + 235#64) (live : s.ms = none) (cells : CellFrame start s.mem)
    (stack : s.regs.rsp = start.place.frameStart + 8#64) :
    ∃ final, Path start.place.code (rawSetupEvents start.place) s final ∧ RawSetup start s final := by
  let a := move s 5 .q .rdx (s.regs.r14 + s.regs.rbp + 24#64)
  let b := localStoreState start.place a 16 .rdx 5
  let final := localStoreState start.place b 24 .rdi 5
  have aPC : a.rip = start.place.code + 240#64 := by
    change s.rip + 5#64 = _
    rw [pc, BitVec.add_assoc] <;> rfl
  have bPC : b.rip = start.place.code + 245#64 := by
    change a.rip + 5#64 = _
    rw [aPC, BitVec.add_assoc] <;> rfl
  have finalPC : final.rip = start.place.code + 250#64 := by
    change b.rip + 5#64 = _
    rw [bPC, BitVec.add_assoc] <;> rfl
  have p0 := fetchOnlyRow (before := s) (after := a) entry setupRows.1 cells pc live live
    (addressIndexed s live .rdx .r14 .rbp 24 5) rfl
  have ⟨p1, bCells⟩ := localStoreRow entry setupRows.2.1 aPC live cells stack (by decide)
  have ⟨p2, finalCells⟩ := localStoreRow entry setupRows.2.2 bPC live bCells stack (by decide)
  have memory : final.mem = (s.mem.writeSize .q (start.place.frameStart + 24#64)
    final.regs.rdx).writeSize .q (start.place.frameStart + 32#64) s.regs.rdi := rfl
  refine ⟨final, p0.append (p1.append p2), ⟨finalPC, live, finalCells, memory, rfl, ?_, ?_, ?_⟩⟩
  · intro r other
    cases r <;> first | contradiction | rfl
  · rw [memory, readOtherWord _ (localWordsApart entry (l := 24) (r := 32)
      (by decide) (by decide) (by decide)), readSize_writeSize_q]
  · rw [memory, readSize_writeSize_q]

end Snappy.FrameUncompress.X86_64

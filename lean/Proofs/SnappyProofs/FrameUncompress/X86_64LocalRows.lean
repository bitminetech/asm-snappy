import SnappyProofs.FrameUncompress.X86_64ReaderSetup

namespace Snappy.FrameUncompress.X86_64

open X86
open Snappy.ReadLength.X86_64 (Access Region)
open Snappy.GetUncompressedLength.X86_64 (WordDisjoint)

theorem localWordsApart {start : Invocation} (entry : Entry start) {l r : Nat}
    (left : l + 8 ≤ 112) (right : r + 8 ≤ 112) (order : l + 8 ≤ r ∨ r + 8 ≤ l) :
    WordDisjoint (start.place.frameStart + BitVec.ofNat 64 l) (start.place.frameStart + BitVec.ofNat 64 r) :=
  localWordsDisjoint entry left right order

theorem localWordApartFromCall {start : Invocation} (entry : Entry start) {l : Nat}
    (left : l + 8 ≤ 112) (order : 8 ≤ l) :
    WordDisjoint (start.place.frameStart + BitVec.ofNat 64 l) start.place.frameStart := by
  simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using
    localWordsApart entry (r := 0) left (by decide) (Or.inr (by simpa using order))

def storeLocal (disp : Nat) (source : GPR) (length : Nat) : Instr :=
  ⟨.mov .q (.mem (direct .rsp (BitVec.ofNat 64 disp))) (.reg source), length⟩

def localStoreState (p : Placement) (s : Cpu) (disp : Nat) (source : GPR) (length : Nat) : Cpu :=
  store s length .q (p.frameStart + BitVec.ofNat 64 (disp + 8)) (s.regs.get source)

def localStoreEvent (p : Placement) (offset disp length : Nat) : List Access :=
  fetchEvent p.code offset length ++ [⟨.write, p.frameStart + BitVec.ofNat 64 (disp + 8), 8⟩]

theorem localStoreRow {start : Invocation} (entry : Entry start) {s : Cpu} {offset disp length : Nat} {source : GPR}
    (row : CheckedRow offset (storeLocal disp source length))
    (pc : s.rip = start.place.code + BitVec.ofNat 64 offset) (live : s.ms = none)
    (memory : CellFrame start s.mem) (stack : s.regs.rsp = start.place.frameStart + 8#64) (fit : disp + 16 ≤ 112) :
    Path start.place.code [localStoreEvent start.place offset disp length] s
      (localStoreState start.place s disp source length) ∧
    CellFrame start (localStoreState start.place s disp source length).mem := by
  have address : s.regs.rsp + BitVec.ofNat 64 disp = start.place.frameStart + BitVec.ofNat 64 (disp + 8) := by
    rw [stack, BitVec.add_assoc, BitVec.ofNat_add, BitVec.add_comm (8#64)]
  have effect : step (storeLocal disp source length) s = localStoreState start.place s disp source length := by
    unfold storeLocal localStoreState
    rw [storeWord s live .rsp source (BitVec.ofNat 64 disp) length]
    change store s length .q (s.regs.rsp + BitVec.ofNat 64 disp) _ = _
    rw [address]
  have ran := singleRow (after := localStoreState start.place s disp source length)
    entry row memory pc live live effect
  have observation : instructionAccesses (storeLocal disp source length) (storeLocal disp source length).len s =
      localStoreEvent start.place offset disp length := by
    simp only [storeLocal, instructionAccesses, Snappy.ReadLength.X86_64.instrAccesses, directAddress, Regs.get]
    change ([⟨.fetch, s.rip, length⟩, ⟨.write, s.regs.rsp + BitVec.ofNat 64 disp, 8⟩] : List Access) = _
    rw [pc, address]
    rfl
  rw [observation] at ran
  exact ⟨ran, memory.store entry (by simp [Placement.mutable]) (size := .q)
    (localOwned entry (offset := disp + 8) (by change disp + 8 + 8 ≤ 112; omega) (by decide)) _⟩

def callEvent (p : Placement) (offset : Nat) : List Access :=
  fetchEvent p.code offset 5 ++ [⟨.write, p.frameStart, 8⟩]

set_option maxRecDepth 25000 in
theorem callRow {start : Invocation} (entry : Entry start) {s : Cpu} {offset : Nat} {relative : Val} {callee : Region}
    (row : CheckedRow offset ⟨.call (.rel relative), 5⟩)
    (pc : s.rip = start.place.code + BitVec.ofNat 64 offset) (live : s.ms = none)
    (memory : CellFrame start s.mem) (stack : s.regs.rsp = start.place.frameStart + 8#64)
    (exec : callee ∈ start.place.codeRegions) (nonempty : 0 < callee.size)
    (target : start.place.code + BitVec.ofNat 64 (offset + 5) + relative = callee.base) :
    let continuation := start.place.code + BitVec.ofNat 64 (offset + 5)
    let final := (s.push .q continuation).setRip callee.base
    Path start.place.code [callEvent start.place offset] s final ∧
    final.mem = s.mem.writeSize .q start.place.frameStart continuation ∧ CellFrame start final.mem ∧
    final.regs.rsp = start.place.frameStart := by
  dsimp only
  have sp : s.regs.rsp - 8#64 = start.place.frameStart := by
    rw [stack, BitVec.add_sub_cancel]
  have fall : s.rip + 5#64 = start.place.code + BitVec.ofNat 64 (offset + 5) := by
    rw [pc, BitVec.ofNat_add, BitVec.add_assoc]
  have calleePC : s.rip + 5#64 + relative = callee.base := fall ▸ target
  have valid : canonical (s.rip + 5#64 + relative) = true := by
    rw [calleePC]
    have first := (entry.codeValid exec).2 0 nonempty
    change canonical (callee.base + 0#64) = true at first
    simpa only [BitVec.add_zero] using first
  have effect : step ⟨.call (.rel relative), 5⟩ s =
      (s.push .q (start.place.code + BitVec.ofNat 64 (offset + 5))).setRip callee.base := by
    have native : step ⟨.call (.rel relative), 5⟩ s =
        (s.push .q (s.rip + 5#64)).setRip (s.rip + 5#64 + relative) := by
      simp [step, Cpu.stopped, live, valid, Cpu.setRip]
    rwa [calleePC, fall] at native
  have taken := singleRow (after := (s.push .q (start.place.code + BitVec.ofNat 64 (offset + 5))).setRip callee.base)
    entry row memory pc live live effect
  have observes : instructionAccesses ⟨.call (.rel relative), 5⟩ 5 s = callEvent start.place offset := by
    change ([⟨.fetch, s.rip, 5⟩, ⟨.write, s.regs.rsp - 8#64, 8⟩] : List Access) = _
    rw [pc, sp]
    rfl
  change Path start.place.code [instructionAccesses ⟨.call (.rel relative), 5⟩ 5 s] s _ at taken
  rw [observes] at taken
  have owns := localOwned entry (offset := 0) (width := 8) (by decide) (by decide)
  have ownsStack : start.place.scratch.contains start.place.frameStart 8 := by
    simpa only [localSlot, BitVec.add_zero] using owns
  refine ⟨taken, ?_, ?_, sp⟩
  · change s.mem.writeSize .q (s.regs.rsp - 8#64) _ = _
    rw [sp]
  · change CellFrame start (s.mem.writeSize .q (s.regs.rsp - 8#64) _)
    rw [sp]
    exact memory.store entry (by simp [Placement.mutable]) (size := .q) ownsStack _

end Snappy.FrameUncompress.X86_64

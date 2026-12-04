import SnappyProofs.FrameUncompress.X86_64TagGate

namespace Snappy.FrameUncompress.X86_64

open X86
open Snappy.ReadLength.X86_64 (Access)

private def returnLength : Instr := ⟨.mov .q (.reg .rax) (.mem (direct .rsp 16)), 5⟩
private def returnUsed : Instr := ⟨.mov .q (.reg .rcx) (.mem (direct .rsp 24)), 5⟩

set_option maxRecDepth 25000 in
private theorem readerReturnRows :
    CheckedRow 321 (testWord .rax 3) ∧ CheckedRow 324 ⟨.jcc .ne 168, 6⟩ ∧
    CheckedRow 330 returnLength ∧ CheckedRow 335 returnUsed := by decide +kernel

def readerReturnEvents (p : Placement) (failed : Bool) : List (List Access) :=
  [fetchEvent p.code 321 3, fetchEvent p.code 324 6] ++ if failed then [] else
    [fetchEvent p.code 330 5 ++ [⟨.read, p.frameStart + 24#64, 8⟩],
      fetchEvent p.code 335 5 ++ [⟨.read, p.frameStart + 32#64, 8⟩]]

structure ReaderReturn (start : Invocation) (before after : Cpu) : Prop where
  pc : after.rip = start.place.code + (if before.regs.rax = 0#64 then 340#64 else 498#64)
  live : after.ms = none
  memory : after.mem = before.mem
  kept : ∀ r : GPR, r ≠ .rax → r ≠ .rcx → after.regs.get r = before.regs.get r
  preserved : Snappy.UncompressBlock.X86_64.preserved after =
    Snappy.UncompressBlock.X86_64.preserved before
  values : before.regs.rax = 0#64 → after.regs.rax = before.mem.readSize .q (start.place.frameStart + 24#64) ∧
    after.regs.rcx = before.mem.readSize .q (start.place.frameStart + 32#64)

set_option maxRecDepth 25000 in
set_option maxHeartbeats 8000000 in
theorem replayReaderReturn {start : Invocation} (entry : Entry start) {s : Cpu}
    (pc : s.rip = start.place.code + 321#64) (live : s.ms = none) (memory : CellFrame start s.mem)
    (stack : s.regs.rsp = start.place.frameStart + 8#64) :
    ∃ final, Path start.place.code (readerReturnEvents start.place (decide (s.regs.rax ≠ 0#64))) s final ∧
      ReaderReturn start s final := by
  let a := testedWord s .rax 3
  let b := a.setRip (start.place.code + BitVec.ofNat 64 (if Cc.ne.eval a.flags then 498 else 324 + 6))
  have aPC : a.rip = start.place.code + 324#64 := by
    change s.rip + 3#64 = _
    rw [pc, BitVec.add_assoc] <;> rfl
  have tested := fetchOnlyRow (before := s) (after := a) entry readerReturnRows.1 memory pc live live (testWordStep s .rax 3 live) rfl
  change Path start.place.code [fetchEvent start.place.code 321 3] s a at tested
  have branched := conditionalRow entry readerReturnRows.2.1 aPC live memory
    (show BitVec.ofNat 64 (324 + 6) + 168 = 498#64 by decide +kernel) (by decide : 498 < 567)
  change Path start.place.code [fetchEvent start.place.code 324 6] a b at branched
  have failed : Cc.ne.eval a.flags = decide (s.regs.rax ≠ 0#64) := by
    change Bool.not a.flags.zf = _
    rw [testedWordZero]
    change (!decide (s.regs.rax = 0#64)) = _
    simp
  by_cases success : s.regs.rax = 0#64
  · have bPC : b.rip = start.place.code + 330#64 := by
      change start.place.code + BitVec.ofNat 64 (if Cc.ne.eval a.flags then 498 else 324 + 6) = _
      rw [failed]
      simp [success]
    let c := move b 5 .q .rax (s.mem.readSize .q (start.place.frameStart + 24#64))
    let d := move c 5 .q .rcx (s.mem.readSize .q (start.place.frameStart + 32#64))
    have cPC : c.rip = start.place.code + 335#64 := by
      change b.rip + 5#64 = _
      rw [bPC, BitVec.add_assoc] <;> rfl
    have widthAddress : b.regs.rsp + 16#64 = start.place.frameStart + 24#64 := by
      change s.regs.rsp + 16#64 = _
      rw [stack, BitVec.add_assoc] <;> rfl
    have usedAddress : c.regs.rsp + 24#64 = start.place.frameStart + 32#64 := by
      change s.regs.rsp + 24#64 = _
      rw [stack, BitVec.add_assoc] <;> rfl
    have cStep : step returnLength b = c := by
      have h := loadDirect b live .q .rax .rsp 16 5
      change step returnLength b = move b 5 .q .rax (s.mem.readSize .q (b.regs.rsp + 16#64)) at h
      rwa [widthAddress] at h
    have dStep : step returnUsed c = d := by
      have h := loadDirect c live .q .rcx .rsp 24 5
      change step returnUsed c = move c 5 .q .rcx (s.mem.readSize .q (c.regs.rsp + 24#64)) at h
      rwa [usedAddress] at h
    have lengthRow := singleRow (before := b) (after := c) entry readerReturnRows.2.2.1 memory bPC live live cStep
    have countRow := singleRow (before := c) (after := d) entry readerReturnRows.2.2.2 memory cPC live live dStep
    have lengthAccess : instructionAccesses returnLength returnLength.len b =
        fetchEvent start.place.code 330 5 ++ [⟨.read, start.place.frameStart + 24#64, 8⟩] := by
      simp only [returnLength, instructionAccesses, Snappy.ReadLength.X86_64.instrAccesses,
        List.append_nil, directAddress, Regs.get]
      change ([⟨.fetch, b.rip, 5⟩, ⟨.read, b.regs.rsp + 16#64, 8⟩] : List Access) = _
      rw [bPC, widthAddress]
      rfl
    have countAccess : instructionAccesses returnUsed returnUsed.len c =
        fetchEvent start.place.code 335 5 ++ [⟨.read, start.place.frameStart + 32#64, 8⟩] := by
      simp only [returnUsed, instructionAccesses, Snappy.ReadLength.X86_64.instrAccesses,
        List.append_nil, directAddress, Regs.get]
      change ([⟨.fetch, c.rip, 5⟩, ⟨.read, c.regs.rsp + 24#64, 8⟩] : List Access) = _
      rw [cPC, usedAddress]
      rfl
    rw [lengthAccess] at lengthRow
    rw [countAccess] at countRow
    refine ⟨d, ?_, ⟨?_, live, rfl, ?_, rfl, fun _ => ⟨rfl, rfl⟩⟩⟩
    · simpa [readerReturnEvents, success] using tested.append (branched.append (lengthRow.append countRow))
    · change c.rip + 5#64 = _
      rw [cPC, BitVec.add_assoc, ite_eq_left success] <;> rfl
    · intro r notRax notRcx
      cases r <;> first | contradiction | rfl
  · refine ⟨b, ?_, ⟨?_, live, rfl, fun _ _ _ => rfl, rfl, fun h => False.elim (success h)⟩⟩
    · simpa [readerReturnEvents, success] using tested.append branched
    · change start.place.code + BitVec.ofNat 64 (if Cc.ne.eval a.flags then 498 else 324 + 6) = _
      rw [failed]
      simp [success]

end Snappy.FrameUncompress.X86_64

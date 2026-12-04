import SnappyProofs.FrameUncompress.X86_64ControlRows

namespace Snappy.FrameUncompress.X86_64

open X86
open Snappy.ReadLength.X86_64 (Access)

inductive Refusal where
  | corrupt | capacity | identifier | unskippable | chunkLength | checksum | shortInput | longOutput

def Refusal.reason : Refusal → SnappyReference.Refusal
  | .corrupt => .corrupt
  | .capacity => .bufferTooSmall
  | .identifier => .streamIdentifier
  | .unskippable => .unskippableChunk
  | .chunkLength => .chunkLength
  | .checksum => .checksum
  | .shortInput => .truncated
  | .longOutput => .tooLong

def Refusal.offset : Refusal → Nat
  | .corrupt => 498
  | .capacity => 505
  | .identifier => 512
  | .unskippable => 519
  | .chunkLength => 526
  | .checksum => 533
  | .shortInput => 540
  | .longOutput => 547

def Refusal.status (r : Refusal) : Instr :=
  ⟨.mov .d (.reg .rax) (.imm (BitVec.ofNat 64 r.reason.status)), 5⟩

def Refusal.jump (r : Refusal) : Instr :=
  ⟨.jmp (.rel (BitVec.ofNat 64 (552 - (r.offset + 7)))), 2⟩

private theorem statusAt (r : Refusal) : CheckedRow r.offset r.status := by
  cases r <;> decide +kernel

private theorem jumpAt (r : Refusal) (atJump : r.offset + 5 ≠ 552) :
    CheckedRow (r.offset + 5) r.jump := by
  cases r <;> first | decide +kernel | contradiction

private theorem jumpValue (r : Refusal) (atJump : r.offset + 5 ≠ 552) :
    BitVec.ofNat 64 (r.offset + 5 + 2) + BitVec.ofNat 64 (552 - (r.offset + 7)) = 552#64 := by
  cases r <;> first | decide +kernel | contradiction

set_option linter.unusedSimpArgs false in
private theorem writeStatus (r : Refusal) (s : Cpu) (live : s.ms = none) :
    step r.status s = move s 5 .d .rax (BitVec.ofNat 64 r.reason.status) := by
  simp [Refusal.status, step, Cpu.stopped, live, wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.writeOperand,
    Cpu.setReg, Cpu.setRip, move, Value.writeView]
  all_goals cases r <;> rfl

def refusalEvents (base : Val) (r : Refusal) : List (List Access) :=
  [fetchEvent base r.offset 5] ++
    if r.offset + 5 = 552 then [] else [fetchEvent base (r.offset + 5) 2]

set_option maxRecDepth 25000 in
set_option maxHeartbeats 7500000 in
theorem refuseAt {start : Invocation} (entry : Entry start) (r : Refusal) {s : Cpu}
    (pc : s.rip = start.place.code + BitVec.ofNat 64 r.offset)
    (live : s.ms = none) (memory : CellFrame start s.mem) :
    ∃ final, Path start.place.code (refusalEvents start.place.code r) s final ∧
      final.rip = start.place.code + 552#64 ∧ final.regs.rax = BitVec.ofNat 64 r.reason.status ∧
      final.regs.rsp = s.regs.rsp ∧ final.mem = s.mem ∧ final.flags = s.flags ∧ final.ms = none := by
  let marked := move s 5 .d .rax (BitVec.ofNat 64 r.reason.status)
  have written := fetchOnlyRow (before := s) (after := marked) entry (statusAt r) memory pc live live
    (writeStatus r s live) rfl
  change Path start.place.code [fetchEvent start.place.code r.offset 5] s marked at written
  have ready : marked.rip = start.place.code + BitVec.ofNat 64 (r.offset + 5) := by
    change s.rip + BitVec.ofNat 64 5 = _
    rw [pc, BitVec.add_assoc, BitVec.ofNat_add]
  have status : marked.regs.rax = BitVec.ofNat 64 r.reason.status := by
    cases r <;> rfl
  by_cases falls : r.offset + 5 = 552
  · rw [falls] at ready
    exact ⟨marked, by simpa only [refusalEvents, falls, ite_true, List.append_nil] using written,
      ready, status, rfl, rfl, rfl, live⟩
  · have after := jumpRow entry (jumpAt r falls) ready live memory (jumpValue r falls) (by decide : 552 < 567)
    exact ⟨marked.setRip (start.place.code + 552#64),
      by simpa only [refusalEvents, falls, ite_false] using written.append after,
      rfl, status, rfl, rfl, rfl, live⟩

end Snappy.FrameUncompress.X86_64

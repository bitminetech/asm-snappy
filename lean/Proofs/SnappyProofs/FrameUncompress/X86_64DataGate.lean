import SnappyProofs.FrameUncompress.X86_64ChunkBounds

namespace Snappy.FrameUncompress.X86_64

open X86
open Snappy.ReadLength.X86_64 (Access)

inductive DataGate
  | checksumWidth
  | rawLimit
  | rawCapacity
  | decodedLimit
  | decodedCapacity

def DataGate.start : DataGate → Nat
  | .checksumWidth => 178
  | .rawLimit => 213
  | .rawCapacity => 226
  | .decodedLimit => 340
  | .decodedCapacity => 358

def DataGate.length : DataGate → Nat
  | .checksumWidth => 4
  | .rawLimit => 7
  | .decodedLimit => 6
  | .rawCapacity | .decodedCapacity => 3

def DataGate.refusal : DataGate → Nat
  | .checksumWidth | .rawLimit | .decodedLimit => 526
  | .rawCapacity | .decodedCapacity => 547

def DataGate.cc : DataGate → Cc
  | .checksumWidth => .b
  | _ => .a

def DataGate.left : DataGate → GPR
  | .checksumWidth | .decodedLimit | .decodedCapacity => .rax
  | .rawLimit | .rawCapacity => .rdi

def DataGate.right (gate : DataGate) (s : Cpu) : Val :=
  match gate with
  | .checksumWidth => 4#64
  | .rawLimit | .decodedLimit => 65536#64
  | .rawCapacity => s.regs.r8
  | .decodedCapacity => s.regs.rdx

private def comparison (gate : DataGate) : Instr :=
  ⟨.bin .cmp .q (.reg gate.left) (match gate with
    | .checksumWidth => .imm 4
    | .rawLimit | .decodedLimit => .imm 65536
    | .rawCapacity => .reg .r8
    | .decodedCapacity => .reg .rdx), gate.length⟩

def DataGate.next (gate : DataGate) : Nat := gate.start + gate.length + 6

private def displacement (gate : DataGate) : Val :=
  BitVec.ofNat 64 gate.refusal - BitVec.ofNat 64 gate.next

private def branch (gate : DataGate) : Instr := ⟨.jcc gate.cc (displacement gate), 6⟩

set_option maxRecDepth 25000 in
private theorem rows (gate : DataGate) :
    CheckedRow gate.start (comparison gate) ∧ CheckedRow (gate.start + gate.length) (branch gate) := by
  cases gate <;> decide +kernel

def DataGate.rejects (gate : DataGate) (s : Cpu) : Prop :=
  match gate with
  | .checksumWidth => (s.regs.get gate.left).toNat < (gate.right s).toNat
  | _ => (gate.right s).toNat < (s.regs.get gate.left).toNat

instance (gate : DataGate) (s : Cpu) : Decidable (gate.rejects s) := by
  cases gate <;> exact Nat.decLt _ _

def DataGate.events (gate : DataGate) (p : Placement) : List (List Access) :=
  [fetchEvent p.code gate.start gate.length, fetchEvent p.code (gate.start + gate.length) 6]

set_option maxRecDepth 25000 in
theorem replayDataGateDetailed {start : Invocation} (entry : Entry start) (gate : DataGate) {s : Cpu}
    (pc : s.rip = start.place.code + BitVec.ofNat 64 gate.start)
    (live : s.ms = none) (cells : CellFrame start s.mem) :
    ∃ final, Path start.place.code (gate.events start.place) s final ∧ final.ms = none ∧
      final.regs = s.regs ∧ final.mem = s.mem ∧
      (final.rip = start.place.code + BitVec.ofNat 64 (if gate.rejects s then gate.refusal else gate.next)) ∧
      Snappy.UncompressBlock.X86_64.preserved final = Snappy.UncompressBlock.X86_64.preserved s := by
  let a := compareWords s gate.length (s.regs.get gate.left) (gate.right s)
  have aPC : a.rip = start.place.code + BitVec.ofNat 64 (gate.start + gate.length) := by
    change s.rip + BitVec.ofNat 64 gate.length = _
    rw [pc, BitVec.add_assoc, ← BitVec.ofNat_add]
  have stepA : step (comparison gate) s = a := by
    cases gate
    · exact compareImmediate s live .rax 4 4
    · exact compareImmediate s live .rdi 65536 7
    · exact compareWordRegs s live .rdi .r8 3
    · exact compareImmediate s live .rax 65536 6
    · exact compareWordRegs s live .rax .rdx 3
  have observes : instructionAccesses (comparison gate) (comparison gate).len s =
      [⟨.fetch, s.rip, (comparison gate).len⟩] := by cases gate <;> rfl
  have length : (comparison gate).len = gate.length := by cases gate <;> rfl
  have p0 := fetchOnlyRow (before := s) (after := a) entry (rows gate).1 cells pc live live stepA observes
  rw [length] at p0
  have target : BitVec.ofNat 64 (gate.start + gate.length + 6) + displacement gate =
      BitVec.ofNat 64 gate.refusal := by
    unfold displacement DataGate.next
    bv_omega
  have fits : gate.refusal < 567 := by cases gate <;> decide
  have p1 := conditionalRow entry (rows gate).2 aPC live cells target fits
  let final := a.setRip (start.place.code + BitVec.ofNat 64
    (if gate.cc.eval a.flags then gate.refusal else gate.next))
  change Path start.place.code [fetchEvent start.place.code (gate.start + gate.length) 6] a final at p1
  have taken : gate.cc.eval a.flags = decide (gate.rejects s) := by
    change gate.cc.eval (Flags.sub .q (s.regs.get gate.left) (gate.right s) s.flags) = _
    cases gate
    · exact carryOfSub _ _ _
    all_goals exact aboveOfSub _ _ _
  refine ⟨final, p0.append p1, live, rfl, rfl, ?_, rfl⟩
  change start.place.code + BitVec.ofNat 64 (if gate.cc.eval a.flags then gate.refusal else gate.next) = _
  rw [taken]
  by_cases reject : gate.rejects s <;> simp [reject]

theorem replayDataGate {start : Invocation} (entry : Entry start) (gate : DataGate) {s : Cpu}
    (pc : s.rip = start.place.code + BitVec.ofNat 64 gate.start)
    (live : s.ms = none) (cells : CellFrame start s.mem) :
    ∃ final, Path start.place.code (gate.events start.place) s final ∧ final.ms = none ∧
      final.regs = s.regs ∧ final.mem = s.mem ∧
      final.rip = start.place.code + BitVec.ofNat 64 (if gate.rejects s then gate.refusal else gate.next) := by
  obtain ⟨final, ran, working, regs, memory, next, _⟩ := replayDataGateDetailed entry gate pc live cells
  exact ⟨final, ran, working, regs, memory, next⟩

end Snappy.FrameUncompress.X86_64

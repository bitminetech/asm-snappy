import SnappyProofs.FrameUncompress.X86_64HeaderGate
import SnappyProofs.FrameUncompress.X86_64Exit
import SnappyProofs.FrameUncompress.X86_64Streams

namespace Snappy.FrameUncompress.X86_64

open X86
open Snappy.UncompressBlock.X86_64 (ByteView)

def cursorRegister : GPR → Bool
  | .rbx | .r12 | .r13 | .r14 | .r15 | .rbp | .rsp => true
  | _ => false

def SameCursor (before after : Cpu) : Prop :=
  ∀ reg : GPR, cursorRegister reg = true → after.regs.get reg = before.regs.get reg

theorem SameCursor.trans {a b c : Cpu} (first : SameCursor a b) (last : SameCursor b c) : SameCursor a c :=
  fun r fixed => (last r fixed).trans (first r fixed)

theorem SameCursor.regs {a b : Cpu} (preserved : b.regs = a.regs) : SameCursor a b :=
  fun r _ => congrArg (·.get r) preserved

theorem SameCursor.ofVolatile {a b : Cpu} (r : GPR) (ordinary : cursorRegister r = false)
    (kept : ∀ t : GPR, t ≠ r → b.regs.get t = a.regs.get t) : SameCursor a b :=
  fun t h => kept t (fun equal => by subst t; rw [h] at ordinary; contradiction)

theorem SameCursor.header {a b : Cpu}
    (values : b.regs = (a.regs.set .rcx b.regs.rcx).set .rax b.regs.rax) : SameCursor a b := by
  intro r fixed
  rw [values]
  cases r <;> first | contradiction | rfl

structure CursorValues (start : Invocation) (s : Cpu) (used produced : Nat) : Prop where
  data : s.regs.rbx = start.place.data
  size : s.regs.r12.toNat = start.place.bytes.size
  target : s.regs.r13.toNat = start.place.length
  output : s.regs.r14 = start.place.output
  consumed : s.regs.r15.toNat = used
  produced : s.regs.rbp.toNat = produced
  stack : s.regs.rsp = start.place.frameStart + 8#64

theorem CursorValues.keep {start : Invocation} {a b : Cpu} {used produced : Nat}
    (state : CursorValues start a used produced) (fixed : SameCursor a b) :
    CursorValues start b used produced := by
  have l0 : b.regs.rbx = a.regs.rbx := fixed .rbx rfl
  have l1 : b.regs.r12 = a.regs.r12 := fixed .r12 rfl
  have l2 : b.regs.r13 = a.regs.r13 := fixed .r13 rfl
  have l3 : b.regs.r14 = a.regs.r14 := fixed .r14 rfl
  have l4 : b.regs.r15 = a.regs.r15 := fixed .r15 rfl
  have l5 : b.regs.rbp = a.regs.rbp := fixed .rbp rfl
  have l6 : b.regs.rsp = a.regs.rsp := fixed .rsp rfl
  exact ⟨l0.trans state.data, (congrArg BitVec.toNat l1).trans state.size, (congrArg BitVec.toNat l2).trans state.target,
    l3.trans state.output, (congrArg BitVec.toNat l4).trans state.consumed,
    (congrArg BitVec.toNat l5).trans state.produced, l6.trans state.stack⟩

theorem CursorValues.usedWord {start : Invocation} {s : Cpu} {used produced : Nat}
    (state : CursorValues start s used produced) : s.regs.r15 = BitVec.ofNat 64 used := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, ← state.consumed, Nat.mod_eq_of_lt s.regs.r15.isLt]

theorem CursorValues.producedWord {start : Invocation} {s : Cpu} {used produced : Nat}
    (state : CursorValues start s used produced) : s.regs.rbp = BitVec.ofNat 64 produced := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, ← state.produced, Nat.mod_eq_of_lt s.regs.rbp.isLt]

theorem CursorValues.targetWord {start : Invocation} {s : Cpu} {used produced : Nat}
    (state : CursorValues start s used produced) : s.regs.r13 = BitVec.ofNat 64 start.place.length := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, ← state.target, Nat.mod_eq_of_lt s.regs.r13.isLt]

structure LoopMemory (start : Invocation) (memory : Mem) (output : ByteArray) : Prop where
  frame : CellFrame start memory
  saved : SaveSlots start memory
  consumedSlot : memory.readSize .q (start.place.frameStart + 48#64) = start.place.consumed
  capacityWord : memory.readSize .q start.place.output = start.cpu.mem.readSize .q start.place.output
  decoded : ByteView memory (start.place.output + 24#64) output

structure LoopCursor (start : Invocation) (s : Cpu) (used : Nat) (output : ByteArray) : Prop where
  pc : s.rip = start.place.code + 64#64
  live : s.ms = none
  values : CursorValues start s used output.size
  memory : LoopMemory start s.mem output
  inputBound : used ≤ start.place.bytes.size
  outputBound : output.size ≤ start.place.length
  capacity : 24 + start.place.length ≤ start.place.capacity

theorem LoopCursor.header {start : Invocation} {s : Cpu} {used : Nat} {output : ByteArray}
    (state : LoopCursor start s used output) : HeaderLoop start s used output.size :=
  ⟨state.pc, state.live, state.memory.frame, state.values.data, state.values.size, state.values.target, state.values.output,
    state.values.consumed, state.values.produced, state.values.stack, state.inputBound, state.outputBound⟩

end Snappy.FrameUncompress.X86_64

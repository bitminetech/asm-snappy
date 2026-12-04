import SnappyProofs.FrameUncompress.RISCV64ChunkFront
import SnappyProofs.FrameUncompress.RISCV64Exit
import SnappyProofs.FrameUncompress.RISCV64Advance
import SnappyProofs.UncompressBlock.RISCV64TransferReference

noncomputable section

namespace Snappy.FrameUncompress.RISCV64

open SnappyProofs.RISCV64Scalar
open Snappy.UncompressBlock.RISCV64 (ByteView)
open Snappy.ReadLength.RISCV64 (Event)

structure LoopReady (start : Invocation) (current : Cursor start) (used : Nat) (produced : ByteArray) : Prop where
  regs : HeaderLoop start current.cpu used produced.size
  frame : FrameSaved start current.memory
  kept : KeptOutsideFrame start current.cpu
  capacity : current.memory.read64 start.place.output = start.memory.read64 start.place.output
  enough : 24 + start.place.length ≤ start.place.capacity
  payload : ByteView current.memory (start.place.output + 24#64) produced

structure LoopRegs (past next : CPU) : Prop where
  sp : next.reg 2 = past.reg 2
  data : next.reg 9 = past.reg 9
  count : next.reg 18 = past.reg 18
  length : next.reg 19 = past.reg 19
  output : next.reg 20 = past.reg 20
  consumed : next.reg 21 = past.reg 21
  used : next.reg 22 = past.reg 22
  produced : next.reg 23 = past.reg 23

theorem LoopRegs.ofFront {past next : CPU} (same : FrontKeeps past next) : LoopRegs past next :=
  ⟨same 2 (by decide) (by decide) (by decide) (by decide) (by decide),
   same 9 (by decide) (by decide) (by decide) (by decide) (by decide),
   same 18 (by decide) (by decide) (by decide) (by decide) (by decide),
   same 19 (by decide) (by decide) (by decide) (by decide) (by decide),
   same 20 (by decide) (by decide) (by decide) (by decide) (by decide),
   same 21 (by decide) (by decide) (by decide) (by decide) (by decide),
   same 22 (by decide) (by decide) (by decide) (by decide) (by decide),
   same 23 (by decide) (by decide) (by decide) (by decide) (by decide)⟩

theorem HeaderLoop.transport {start : Invocation} {original next : CPU} {used produced : Nat}
    (old : HeaderLoop start original used produced) (same : LoopRegs original next)
    (pc : next.pc = start.place.code + 62#64) : HeaderLoop start next used produced :=
  ⟨pc, same.sp.trans old.stack, same.data.trans old.data, congrArg BitVec.toNat same.count |>.trans old.size,
    congrArg BitVec.toNat same.length |>.trans old.wanted, same.output.trans old.output,
    same.consumed.trans old.consumed, same.used.trans old.usedWord,
    congrArg BitVec.toNat same.used |>.trans old.usedValue, congrArg BitVec.toNat same.produced |>.trans old.producedValue,
    old.inputBound, old.outputBound⟩

theorem LoopRegs.trans {a b c : CPU} (first : LoopRegs a b) (second : LoopRegs b c) : LoopRegs a c :=
  ⟨second.sp.trans first.sp, second.data.trans first.data, second.count.trans first.count, second.length.trans first.length,
    second.output.trans first.output, second.consumed.trans first.consumed, second.used.trans first.used,
    second.produced.trans first.produced⟩

theorem LoopRegs.atPC {a b : CPU} (regs : LoopRegs a b) (pc : Addr) :
    LoopRegs a {b with pc := pc} :=
  ⟨regs.sp, regs.data, regs.count, regs.length, regs.output, regs.consumed, regs.used, regs.produced⟩

theorem regNat (value : Addr) (size : Nat) (count : value.toNat = size) : value = BitVec.ofNat 64 size := by
  apply BitVec.eq_of_toNat_eq
  have bound := value.isLt
  rw [count, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

def canAdvance (p : Placement) (used size : Nat) : Prop := used + 4 + size ≤ p.bytes.size

theorem advanceLoop {start : Invocation} (entry : Entry start) {original : Cursor start} {used : Nat}
    {output : ByteArray} (ready : LoopReady start original used output) (before : Cursor start) (size : Nat)
    (pc : before.cpu.pc = start.place.code + 422#64)
    (word : (before.cpu.reg 24).toNat = size)
    (within : canAdvance start.place used size) (same : LoopRegs original.cpu before.cpu)
    (memory : before.memory = original.memory)
    (keep : KeptOutsideFrame start before.cpu) :
    ∃ after : Cursor start, Path start.place.code (advanceEvents start.place) before.machine after.machine ∧
      LoopReady start after (used + 4 + size) output := by
  obtain ⟨after, trace, next, usedReg, kept, mem⟩ := advanceChunk entry before pc
  have wordOut : after.cpu.reg 22 = BitVec.ofNat 64 (used + 4 + size) := by
    rw [usedReg, same.used, ready.regs.usedWord, regNat _ _ word, BitVec.ofNat_add, BitVec.ofNat_add]
    bv_omega
  have fits : used + 4 + size < 2^64 := by
    have a := entry.dataEnd
    unfold canAdvance at within
    omega
  have values : HeaderLoop start after.cpu (used + 4 + size) output.size := by
    refine ⟨next, (kept 2 (by decide)).trans (same.sp.trans ready.regs.stack),
      (kept 9 (by decide)).trans (same.data.trans ready.regs.data), ?_, ?_,
      (kept 20 (by decide)).trans (same.output.trans ready.regs.output),
      (kept 21 (by decide)).trans (same.consumed.trans ready.regs.consumed), wordOut, ?_, ?_, within, ready.regs.outputBound⟩
    · rw [kept 18 (by decide), same.count, ready.regs.size]
    · rw [kept 19 (by decide), same.length, ready.regs.wanted]
    · rw [wordOut, BitVec.toNat_ofNat, Nat.mod_eq_of_lt fits]
    · rw [kept 23 (by decide), same.produced, ready.regs.producedValue]
  have noClobber : KeptOutsideFrame start after.cpu := by
    apply keep.update
    intro r _ _ nonslot
    apply kept
    intro eq
    subst r
    exact nonslot (by decide)
  have finalMemory := mem.trans memory
  exact ⟨after, trace, values, finalMemory.symm ▸ ready.frame, noClobber,
    finalMemory.symm ▸ ready.capacity, ready.enough, finalMemory.symm ▸ ready.payload⟩

end Snappy.FrameUncompress.RISCV64

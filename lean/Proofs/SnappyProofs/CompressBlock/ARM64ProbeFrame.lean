import SnappyProofs.CompressBlock.ARM64Prefix

namespace Snappy.CompressBlock.ARM64
open Arm64

/-- Algorithm parameters that remain live through a hash probe. -/
structure ProbeFrame (before after : State) : Prop where
  scratch : after.readReg64 .x1 = before.readReg64 .x1
  source : after.readReg64 .x3 = before.readReg64 .x3
  length : after.readReg64 .x4 = before.readReg64 .x4
  cursor : after.readReg64 .x5 = before.readReg64 .x5
  shift : after.readReg64 .x6 = before.readReg64 .x6
  limit : after.readReg64 .x8 = before.readReg64 .x8
  emitStart : after.readReg64 .x9 = before.readReg64 .x9
  multiplier : after.readReg64 .x12 = before.readReg64 .x12

theorem ProbeFrame.trans {s t u : State} (a : ProbeFrame s t) (b : ProbeFrame t u) : ProbeFrame s u :=
  ⟨b.scratch.trans a.scratch, b.source.trans a.source, b.length.trans a.length,
    b.cursor.trans a.cursor, b.shift.trans a.shift, b.limit.trans a.limit,
    b.emitStart.trans a.emitStart, b.multiplier.trans a.multiplier⟩

theorem ProbeFrame.ofRegisters {s t : State} (eq : t.regs = s.regs) : ProbeFrame s t := by
  have read (idx : BitVec 5) : t.readReg64 (.gpr idx) = s.readReg64 (.gpr idx) := by
    simp only [State.readReg64, eq]
  exact ⟨read _, read _, read _, read _, read _, read _, read _, read _⟩


/-- The source descriptor and base pointers remain fixed through table
initialization and hashing. -/
structure SpanFrame (before after : State) : Prop where
  table : after.readReg64 .x1 = before.readReg64 .x1
  source : after.readReg64 .x3 = before.readReg64 .x3
  length : after.readReg64 .x4 = before.readReg64 .x4
  output : after.readReg64 .x5 = before.readReg64 .x5

theorem SpanFrame.trans {a b c : State} (ab : SpanFrame a b) (bc : SpanFrame b c) : SpanFrame a c :=
  ⟨bc.table.trans ab.table, bc.source.trans ab.source, bc.length.trans ab.length, bc.output.trans ab.output⟩

theorem ProbeFrame.span {a b : State} (frame : ProbeFrame a b) : SpanFrame a b :=
  ⟨frame.scratch, frame.source, frame.length, frame.cursor⟩

theorem SpanFrame.ofRegisters {a b : State} (same : b.regs = a.regs) : SpanFrame a b :=
  (ProbeFrame.ofRegisters same).span

end Snappy.CompressBlock.ARM64

import SnappyProofs.CompressBlock.X86_64Certificate
import SnappyProofs.CompressBlock.X86_64TableSource
import SnappyProofs.CompressBlock.X86_64LargeSetup

namespace Snappy.CompressBlock.X86_64

open X86

/-- The exact match schedule reserves five bytes for the pending tags. -/
def tightOutput (length : Nat) : Nat := 5 + length + length / 6

theorem tightOutput_le (length : Nat) : tightOutput length ≤ SnappyReference.blockBound length := by
  unfold tightOutput SnappyReference.blockBound
  omega

structure BlockPlacement where
  code : Val
  source : Val
  length : Nat
  table : Val
  output : Val
  stack : Val

structure Geometry (p : BlockPlacement) : Prop where
  canonicalCode : ∀ i < 864, canonical (p.code + BitVec.ofNat 64 i) = true
  length : p.length ≤ 65536
  tableFit : p.table.toNat + 32768 < 2 ^ 64
  codeTable : TableCodeSeparate p.code p.table 16384
  sourceTable : TableSourceSeparate p.source p.table p.length 16384
  sourceOutput : ∀ i < p.length, ∀ j < tightOutput p.length,
    p.source + BitVec.ofNat 64 i ≠ p.output + BitVec.ofNat 64 j
  codeOutput : ∀ i < 864, ∀ j < tightOutput p.length,
    p.code + BitVec.ofNat 64 i ≠ p.output + BitVec.ofNat 64 j
  tableOutput : ∀ j < tightOutput p.length, OutsideTable p.table 16384
    (p.output + BitVec.ofNat 64 j)

structure BodyRegisters (p : BlockPlacement) (s : Cpu) (written : Nat) : Prop where
  source : s.regs.r8 = p.source
  length : s.regs.r9.toNat = p.length
  table : s.regs.rsi = p.table
  output : s.regs.r10 = p.output + BitVec.ofNat 64 written
  stack : s.regs.rsp = p.stack

def BodyReadsWithin (p : BlockPlacement) (tableBytes : Nat) (address : Val) : Prop :=
  ContainsByte p.source p.length address ∨ ContainsByte p.table tableBytes address

def BodyWritesWithin (p : BlockPlacement) (tableBytes : Nat) (address : Val) : Prop :=
  ContainsByte p.output (tightOutput p.length) address ∨ ContainsByte p.table tableBytes address

abbrev BodyTraceWithin (p : BlockPlacement) (tableBytes : Nat) (trace : List Access) : Prop :=
  DataTrace (BodyReadsWithin p tableBytes) (BodyWritesWithin p tableBytes) trace

abbrev BodyTrace (p : BlockPlacement) (trace : List Access) : Prop :=
  BodyTraceWithin p 32768 trace

theorem BodyTraceWithin.widen {p : BlockPlacement} {declared maximum : Nat} {seen : List Access}
    (observed : BodyTraceWithin p declared seen) (fit : declared ≤ maximum) : BodyTraceWithin p maximum seen :=
  observed.weaken (fun _ access => access.imp id (fun cell => cell.widen fit))
    (fun _ access => access.imp id (fun cell => cell.widen fit))

theorem BodyRegisters.probe_trace_tight {p : BlockPlacement} {s : Cpu} {output level : Nat} {trace : List Access}
    (registers : BodyRegisters p s output)
    (actual : DataTrace (ProbeReads s level) (ProbeWrites s level) trace) :
    BodyTraceWithin p (2 * tableCapacity level) trace := by
  unfold ProbeReads ProbeWrites at actual
  rw [registers.source, registers.length, registers.table] at actual
  exact actual.weaken (fun _ touch => touch) (fun _ touch => .inr touch)

theorem BodyRegisters.probe_trace {p : BlockPlacement} {s : Cpu} {output level : Nat} {trace : List Access}
    (registers : BodyRegisters p s output) (fit : level ≤ 6)
    (actual : DataTrace (ProbeReads s level) (ProbeWrites s level) trace) : BodyTrace p trace := by
  have cap := (tableCapacity_bounds fit).2
  exact (registers.probe_trace_tight actual).widen (by omega)

theorem BodyRegisters.output_trace {p : BlockPlacement} {s : Cpu} {output growth tableBytes : Nat} {trace : List Access}
    (registers : BodyRegisters p s output) (fit : output + growth ≤ tightOutput p.length)
    (actual : DataTrace (ContainsByte s.regs.r8 s.regs.r9.toNat) (ContainsByte s.regs.r10 growth) trace) :
    BodyTraceWithin p tableBytes trace := by
  rw [registers.source, registers.length, registers.output] at actual
  exact actual.weaken (fun _ touched => .inl touched) (fun _ touched => .inl (touched.shiftInto fit))

theorem BodyRegisters.follow {p : BlockPlacement} {s t : Cpu} {n : Nat}
    (before : BodyRegisters p s n) (step : LayoutStable s t) : BodyRegisters p t n :=
  ⟨step.source.trans before.source, (congrArg BitVec.toNat step.size).trans before.length,
    step.table.trans before.table, step.cursor.trans before.output, step.stack.trans before.stack⟩

theorem Geometry.tableCode {p : BlockPlacement} (g : Geometry p) {slots : Nat} (max : slots ≤ 16384) :
    TableCodeSeparate p.code p.table slots :=
  fun i hi atSlot within => g.codeTable i hi atSlot (Nat.lt_of_lt_of_le within max)

theorem Geometry.tableSource {p : BlockPlacement} (g : Geometry p) {slots : Nat} (max : slots ≤ 16384) :
    TableSourceSeparate p.source p.table p.length slots :=
  fun i hi j hj => g.sourceTable i hi j (Nat.lt_of_lt_of_le hj max)

structure BodyFrame (p : BlockPlacement) (before after : Mem) (written : Nat) : Prop where
  unaffected : ∀ addr, ¬ContainsByte p.output written addr → OutsideTable p.table 16384 addr →
    after.read addr = before.read addr

theorem BodyFrame.table {p : BlockPlacement} {before after : Mem} {slots : Nat} (within : slots ≤ 16384)
    (frame : OutsideTableFrame p.table slots before after) :
    BodyFrame p before after 0 :=
  ⟨fun loc _ untouched => frame loc (fun i hi => untouched i (Nat.lt_of_lt_of_le hi within))⟩

private theorem addOffset (base : Val) (i j : Nat) :
    base + BitVec.ofNat 64 i + BitVec.ofNat 64 j = base + BitVec.ofNat 64 (i + j) := by
  rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat]

theorem BodyFrame.alignedWrites {p : BlockPlacement} {m n : Mem} {first : Nat} {bytes : List UInt8}
    (store : WriteSpan m n (p.output + BitVec.ofNat 64 first) bytes) :
    BodyFrame p m n (first + bytes.length) := by
  constructor
  intro addr outside _
  apply store.outside
  rintro ⟨i, hi, hit⟩
  exact outside ⟨first + i, by omega, hit.trans (addOffset p.output first i)⟩

theorem BodyFrame.thenWithin {p : BlockPlacement} {m n t : Mem} {first last : Nat}
    (a : BodyFrame p m n first) (b : BodyFrame p n t last) (included : first ≤ last) :
    BodyFrame p m t last := by
  constructor
  intro addr outside unchangedTable
  have away : ¬ContainsByte p.output first addr := by
    rintro ⟨i, hi, hit⟩
    exact outside ⟨i, by omega, hit⟩
  exact (b.unaffected addr outside unchangedTable).trans (a.unaffected addr away unchangedTable)

theorem BodyFrame.source {p : BlockPlacement} {m n : Mem} {written : Nat}
    (g : Geometry p) (frame : BodyFrame p m n written) (fits : written ≤ tightOutput p.length) :
    inputView n p.source p.length = inputView m p.source p.length := by
  unfold inputView
  apply congrArg List.toByteArray
  apply spanBytes_eq_of_reads
  intro i hi
  apply frame.unaffected
  · rintro ⟨j, hj, hit⟩
    exact g.sourceOutput i hi j (Nat.lt_of_lt_of_le hj fits) hit
  · exact g.sourceTable i hi

theorem Geometry.source_out {p : BlockPlacement} {s : Cpu} {written reserve : Nat}
    (g : Geometry p) (state : BodyRegisters p s written)
    (fits : written + reserve ≤ tightOutput p.length) :
    ∀ i < s.regs.r9.toNat, ∀ j < reserve,
      s.regs.r8 + BitVec.ofNat 64 i ≠ s.regs.r10 + BitVec.ofNat 64 j := by
  rw [state.length, state.source, state.output]
  intro i hi j hj
  rw [addOffset]
  exact g.sourceOutput i hi _ (by omega)

theorem Geometry.code_out {p : BlockPlacement} {s : Cpu} {written reserve : Nat}
    (g : Geometry p) (state : BodyRegisters p s written)
    (fits : written + reserve ≤ tightOutput p.length) :
    ∀ j < reserve, ∀ i < 864,
      p.code + BitVec.ofNat 64 i ≠ s.regs.r10 + BitVec.ofNat 64 j := by
  rw [state.output]
  intro j hj i hi
  rw [addOffset]
  exact g.codeOutput i hi _ (by omega)

theorem BodyFrame.preserveTable {p : BlockPlacement} {m n : Mem} {first : Nat} {bytes : List UInt8}
    (g : Geometry p) (wrote : WriteSpan m n (p.output + BitVec.ofNat 64 first) bytes)
    (fits : first + bytes.length ≤ tightOutput p.length)
    {slots position : Nat} (cap : slots ≤ 16384) (prior : PriorTable m p.table slots position) :
    PriorTable n p.table slots position := by
  intro index inTable
  have agree : tableRead n p.table index = tableRead m p.table index := by
    apply Mem.readN_congr
    intro byte small
    apply wrote.outside
    rintro ⟨offset, within, hit⟩
    rw [addOffset] at hit
    exact g.tableOutput (first + offset) (by omega) index (by omega) ⟨byte, small, hit.symm⟩
  rw [agree]
  exact prior index inTable

theorem budget_reserve {length position written reserve : Nat} (inside : position ≤ length)
    (budget : 6 * written ≤ 7 * position) (requested : reserve ≤ length - position + 5) :
    written + reserve ≤ tightOutput length := by
  unfold tightOutput
  omega

end Snappy.CompressBlock.X86_64

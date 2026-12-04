import SnappyProofs.UncompressBlock.RISCV64Schedule
import SnappyProofs.UncompressBlock.RISCV64RegisterSteps

noncomputable section

namespace Snappy.UncompressBlock.RISCV64

open LeanRV64D LeanRV64D.Functions SnappyProofs.RISCV64Scalar
open Snappy.ReadLength.RISCV64 (Event Region containsOffset afterWriteView)

inductive SpanKind where
  | source
  | destination

def SpanKind.descriptor : SpanKind → Placement → Region
  | .source, place => place.sourceHeader
  | .destination, place => place.outputHeader

def SpanKind.extent : SpanKind → Placement → Region
  | .source, place => place.source
  | .destination, place => place.output

def SpanKind.start : SpanKind → Nat
  | .source => 0
  | .destination => 6

def SpanKind.arg : SpanKind → Reg
  | .source => 10
  | .destination => 11

def SpanKind.pointer : SpanKind → Reg
  | .source => 12
  | .destination => 14

def SpanKind.limit : SpanKind → Reg
  | .source => 13
  | .destination => 15

private def SpanKind.compArg : SpanKind → BitVec 3
  | .source => 2
  | .destination => 3

private def SpanKind.compPointer : SpanKind → BitVec 3
  | .source => 4
  | .destination => 6

private def SpanKind.compLimit : SpanKind → BitVec 3
  | .source => 5
  | .destination => 7

private theorem prelude_encodings (kind : SpanKind) :
    AtEncoding kind.start 2 (.C_LD (0, .Cregidx kind.compArg, .Cregidx kind.compPointer)) ∧
    AtEncoding (kind.start + 2) 2 (.C_LD (1, .Cregidx kind.compArg, .Cregidx kind.compLimit)) ∧
    AtEncoding (kind.start + 4) 2 (.C_ADD (.Regidx kind.limit, .Regidx kind.pointer)) := by
  cases kind <;> exact ⟨⟨rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl⟩⟩

private theorem spans_are_readable {call : Invocation} (entry : Entry call) (kind : SpanKind)
    (offset : Nat) (slot : offset = 0 ∨ offset = 8) :
    PermittedRead call.place ((kind.descriptor call.place).base + BitVec.ofNat 64 offset) 8 ∧
      ((kind.descriptor call.place).base + BitVec.ofNat 64 offset).toNat % 8 = 0 := by
  have descriptorValid : (kind.descriptor call.place).valid := by
    cases kind
    · exact entry.sourceHeaderValid
    · exact entry.outputHeaderValid
  have descriptorSize : (kind.descriptor call.place).size = 16 := by
    cases kind
    · exact entry.sourceHeaderSize
    · exact entry.outputHeaderSize
  have descriptorAlign : (kind.descriptor call.place).base.toNat % 8 = 0 := by
    cases kind
    · exact entry.sourceAlignment
    · exact entry.outputAlignment
  have inside := containsOffset descriptorValid (width := 8) (offset := offset) (by omega) (by decide)
  have addressNat : ((kind.descriptor call.place).base + BitVec.ofNat 64 offset).toNat =
      (kind.descriptor call.place).base.toNat + offset := by
    unfold Region.valid at descriptorValid
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : offset < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega)]
  refine ⟨?_, by rw [addressNat]; omega⟩
  rcases kind with _ | _
  · exact .inl inside
  · exact .inr (.inl inside)

private theorem unchanged_register (s : CPU) (register written : Reg) (value : Addr)
    (other : register ≠ written) : (s.put written value).reg register = s.reg register := by
  rw [reg_put]
  by_cases zero : register = 0
  · subst register
    rfl
  · rw [ite_eq_right zero, ite_eq_right other]

def spanSchedule (place : Placement) (kind : SpanKind) : List Event :=
  [scheduled place.code kind.start [⟨.read, (kind.descriptor place).base, 8⟩],
    scheduled place.code (kind.start + 2) [⟨.read, (kind.descriptor place).base + 8#64, 8⟩],
    scheduled place.code (kind.start + 4)]

def prologueSchedule (place : Placement) : List Event :=
  spanSchedule place .source ++ spanSchedule place .destination ++ [scheduled place.code 12]

theorem replay_span {call : Invocation} {current : View} (kind : SpanKind)
    (entry : Entry call) (live : Live call current)
    (pc : current.registers.pc = call.place.code + BitVec.ofNat 64 kind.start)
    (argument : current.registers.reg kind.arg = (kind.descriptor call.place).base)
    (memory : current.memory = call.start.memory) :
    ∃ next trace, trace.length = 3 ∧ trace = spanSchedule call.place kind ∧ ScopedPath call.place trace current.machine next.machine ∧ Live call next ∧
      next.registers.pc = call.place.code + BitVec.ofNat 64 (kind.start + 6) ∧
      next.registers.reg kind.pointer = (kind.extent call.place).base ∧
      next.registers.reg kind.limit = (kind.extent call.place).base + BitVec.ofNat 64 (kind.extent call.place).size ∧
      next.memory = current.memory ∧
      (∀ r, r ≠ kind.pointer → r ≠ kind.limit → next.registers.reg r = current.registers.reg r) := by
  have firstGrant := spans_are_readable entry kind 0 (.inl rfl)
  have shape : Snappy.ReadLength.RISCV64.expands (.C_LD (0, .Cregidx kind.compArg, .Cregidx kind.compPointer))
      (.LOAD (0, .Regidx kind.arg, .Regidx kind.pointer, false, 8)) 2 :=
    .inr ⟨rfl, by cases kind <;> intro m <;> rfl⟩
  have first := replay_load .double kind.arg kind.pointer 0 (prelude_encodings kind).1 entry live pc shape
    (by simpa [argument, Width.bytes] using firstGrant.1) (.inr ⟨rfl, by simpa [argument] using firstGrant.2⟩) (by cases kind <;> rfl)
  let loadPointer := Width.double.load current.memory
    (current.registers.reg kind.arg + (0 : BitVec 12).signExtend 64)
  let pointer := writeView current 2 kind.pointer loadPointer
  have pointerLive : Live call pointer := by
    exact first.2
  have pointerPath : ScopedPath call.place [observed current.registers (exactSite kind.start)] current.machine pointer.machine := by
    exact first.1
  have pointerValue : loadPointer = (kind.extent call.place).base := by
    change current.memory.read64 (current.registers.reg kind.arg + 0#64) = _
    rw [memory, argument, BitVec.add_zero]
    cases kind
    · exact entry.sourcePointer
    · exact entry.outputPointer
  have pointerPC : pointer.registers.pc = call.place.code + BitVec.ofNat 64 (kind.start + 2) := by
    simp [pointer, writeView, afterWriteView, pc, BitVec.ofNat_add, BitVec.add_assoc]
  have argUnchanged : pointer.registers.reg kind.arg = (kind.descriptor call.place).base := by
    change (current.registers.put kind.pointer loadPointer).reg kind.arg = _
    exact (unchanged_register current.registers kind.arg kind.pointer loadPointer
      (by cases kind <;> decide)).trans argument
  have secondGrant := spans_are_readable entry kind 8 (.inr rfl)
  have shape : Snappy.ReadLength.RISCV64.expands (.C_LD (1, .Cregidx kind.compArg, .Cregidx kind.compLimit))
      (.LOAD (8, .Regidx kind.arg, .Regidx kind.limit, false, 8)) 2 :=
    .inr ⟨rfl, by cases kind <;> intro m <;> rfl⟩
  have second := replay_load .double kind.arg kind.limit 8 (prelude_encodings kind).2.1
    entry pointerLive pointerPC shape (by simpa [argUnchanged, Width.bytes] using secondGrant.1)
    (.inr ⟨rfl, by simpa [argUnchanged] using secondGrant.2⟩) (by cases kind <;> rfl)
  let loadCount := Width.double.load pointer.memory
    (pointer.registers.reg kind.arg + (8 : BitVec 12).signExtend 64)
  let counted := writeView pointer 2 kind.limit loadCount
  have countLive : Live call counted := by
    exact second.2
  have countPath : ScopedPath call.place [observed pointer.registers (exactSite (kind.start + 2))] pointer.machine counted.machine := by
    exact second.1
  have countValue : loadCount = BitVec.ofNat 64 (kind.extent call.place).size := by
    change current.memory.read64 (pointer.registers.reg kind.arg + 8#64) = _
    rw [memory, argUnchanged]
    cases kind
    · exact entry.sourceCount
    · exact entry.outputCount
  have countPC : counted.registers.pc = call.place.code + BitVec.ofNat 64 (kind.start + 4) := by
    simp [counted, writeView, afterWriteView, pointerPC, BitVec.ofNat_add, BitVec.add_assoc]
  have third := replay_add_compressed kind.limit kind.pointer (prelude_encodings kind).2.2 entry countLive countPC
  let final := writeView counted 2 kind.limit (counted.registers.reg kind.limit + counted.registers.reg kind.pointer)
  have countRegister : counted.registers.reg kind.limit = loadCount := by
    change (pointer.registers.put kind.limit loadCount).reg kind.limit = _
    rw [reg_put]
    cases kind <;> rfl
  have pointerRegister : counted.registers.reg kind.pointer = loadPointer := by
    change (pointer.registers.put kind.limit loadCount).reg kind.pointer = _
    rw [unchanged_register _ _ _ _ (by cases kind <;> decide)]
    change (current.registers.put kind.pointer loadPointer).reg kind.pointer = _
    rw [reg_put]
    cases kind <;> rfl
  refine ⟨final, _, rfl, ?_, (pointerPath.append countPath).append third.1, third.2, ?_, ?_, ?_, rfl, ?_⟩
  · have firstEvent : observed current.registers (exactSite kind.start) =
        scheduled call.place.code kind.start [⟨.read, (kind.descriptor call.place).base, 8⟩] := by
      apply scheduled_at pc
      rw [(prelude_encodings kind).1.exact]
      have access : dataOperations current.registers.reg
          (.C_LD (0, .Cregidx kind.compArg, .Cregidx kind.compPointer)) =
          [⟨.read, current.registers.reg kind.arg + 0#64, 8⟩] := by cases kind <;> rfl
      rw [access, argument, BitVec.add_zero]
    have secondEvent : observed pointer.registers (exactSite (kind.start + 2)) =
        scheduled call.place.code (kind.start + 2) [⟨.read, (kind.descriptor call.place).base + 8#64, 8⟩] := by
      apply scheduled_at pointerPC
      rw [(prelude_encodings kind).2.1.exact]
      have access : dataOperations pointer.registers.reg
          (.C_LD (1, .Cregidx kind.compArg, .Cregidx kind.compLimit)) =
          [⟨.read, pointer.registers.reg kind.arg + 8#64, 8⟩] := by cases kind <;> rfl
      rw [access, argUnchanged]
    have finalEvent := scheduled_at (data := []) countPC (by rw [(prelude_encodings kind).2.2.exact]; rfl)
    rw [firstEvent, secondEvent, finalEvent]
    rfl
  · simp [final, writeView, afterWriteView, countPC, BitVec.ofNat_add, BitVec.add_assoc]
  · change (counted.registers.put kind.limit _).reg kind.pointer = _
    rw [unchanged_register _ _ _ _ (by cases kind <;> decide)]
    exact pointerRegister.trans pointerValue
  · change (counted.registers.put kind.limit _).reg kind.limit = _
    have nonzero : kind.limit ≠ 0 := by cases kind <;> decide
    rw [reg_put, ite_eq_right nonzero, ite_eq_left (Eq.refl _), countRegister, pointerRegister, countValue, pointerValue, BitVec.add_comm]
  · intro r notPointer notLimit
    calc
      final.registers.reg r = counted.registers.reg r :=
        unchanged_register _ _ _ _ notLimit
      _ = pointer.registers.reg r :=
        unchanged_register _ _ _ _ notLimit
      _ = current.registers.reg r :=
        unchanged_register _ _ _ _ notPointer

structure PrologueResult (call : Invocation) (next : View) (trace : List Event) : Prop where
  length : trace.length = 7
  schedule : trace = prologueSchedule call.place
  execution : ScopedPath call.place trace call.start.machine next.machine
  live : Live call next
  loop : next.registers.pc = call.place.code + 14#64
  source : next.registers.reg 12 = call.place.source.base
  inputEnd : next.registers.reg 13 = call.place.source.base + BitVec.ofNat 64 call.place.source.size
  output : next.registers.reg 14 = call.place.output.base
  outputEnd : next.registers.reg 15 = call.place.output.base + BitVec.ofNat 64 call.place.output.size
  cursor : next.registers.reg 16 = call.place.output.base
  memory : next.memory = call.start.memory
  preserved : ∀ r, r ≠ 12 → r ≠ 13 → r ≠ 14 → r ≠ 15 → r ≠ 16 →
    next.registers.reg r = call.start.registers.reg r

theorem replay_prologue {call : Invocation} (entry : Entry call) :
    ∃ next trace, PrologueResult call next trace := by
  have atStart : call.start.registers.pc = call.place.code + BitVec.ofNat 64 SpanKind.source.start := by
    rw [entry.pc]
    exact (BitVec.add_zero _).symm
  obtain ⟨source, first, firstLen, firstSchedule, firstRun, firstLive, sourcePC, sourceBase, sourceEnd, sourceMem, sourceStable⟩ :=
    replay_span .source entry (Live.initial entry) atStart entry.sourceArgument rfl
  have outputArg : source.registers.reg SpanKind.destination.arg = (SpanKind.destination.descriptor call.place).base :=
    (sourceStable 11 (by decide) (by decide)).trans entry.outputArgument
  obtain ⟨both, second, secondLen, secondSchedule, secondRun, secondLive, secondPC, outputBase, outputEnd, bothMem, outputStable⟩ :=
    replay_span .destination entry firstLive sourcePC outputArg sourceMem
  have finalEncoding : AtEncoding 12 2 (.C_MV (.Regidx 16, .Regidx 14)) := ⟨rfl, rfl, rfl, rfl⟩
  have startCursor := replay_move_compressed 16 14 finalEncoding entry secondLive secondPC
  let final := writeView both 2 16 (both.registers.reg 14)
  have unchanged (r : Reg) (safe : r ≠ 16) :
      final.registers.reg r = both.registers.reg r :=
    unchanged_register _ _ _ _ safe
  refine ⟨final, first ++ second ++ _, ⟨by simp [firstLen, secondLen], ?_, (firstRun.append secondRun).append startCursor.1,
    startCursor.2, ?_, ?_, ?_, ?_, ?_, ?_, bothMem.trans sourceMem, ?_⟩⟩
  · have pc12 : both.registers.pc = call.place.code + BitVec.ofNat 64 12 := secondPC
    have lastEvent := scheduled_at (data := []) pc12 (by rw [finalEncoding.exact]; rfl)
    rw [firstSchedule, secondSchedule, lastEvent]
    rfl
  · change both.registers.pc + 2#64 = _
    rw [secondPC, BitVec.add_assoc]
    rfl
  · exact (unchanged 12 (by decide)).trans ((outputStable 12 (by decide) (by decide)).trans sourceBase)
  · exact (unchanged 13 (by decide)).trans ((outputStable 13 (by decide) (by decide)).trans sourceEnd)
  · exact (unchanged 14 (by decide)).trans outputBase
  · exact (unchanged 15 (by decide)).trans outputEnd
  · change (both.registers.put 16 (both.registers.reg 14)).reg 16 = _
    rw [reg_put]
    exact outputBase
  · intro r a b c d e
    exact (unchanged r e).trans ((outputStable r c d).trans (sourceStable r a b))

end Snappy.UncompressBlock.RISCV64

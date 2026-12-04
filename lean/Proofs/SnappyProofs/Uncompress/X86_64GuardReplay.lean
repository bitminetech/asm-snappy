import SnappyProofs.Uncompress.X86_64GuardFlow

namespace Snappy.Uncompress.X86_64

open X86
open Snappy.ReadLength.X86_64 (Access)
open Snappy.GetUncompressedLength.X86_64 (testStatus testStatus_effect)

private theorem offset_add (base : Val) (left right : Nat) :
    base + BitVec.ofNat 64 left + BitVec.ofNat 64 right = base + BitVec.ofNat 64 (left+right) := by
  simp [BitVec.ofNat_add, BitVec.add_assoc]

def readerCheckTrace (cpu : Cpu) : List (List Access) :=
  [observes testStatus testStatus.len cpu, observes skipOnReaderError skipOnReaderError.len (step testStatus cpu)]

theorem replay_reader_check {base : Val} {cpu : Cpu} (live : cpu.ms = none)
    (pc : cpu.rip = base + 41#64) (loaded : ImageLoaded base cpu.mem)
    (target : canonical (cpu.rip + 96#64) = true) :
    Path base (readerCheckTrace cpu) cpu (readerDecision cpu) := by
  have tested := testStatus_effect cpu live
  have nextPc : (step testStatus cpu).rip = base + 44#64 := by
    rw [tested]
    change cpu.rip + 3#64 = base + 44#64
    rw [pc]
    exact offset_add base 41 3
  have active : (step testStatus cpu).ms = none := by
    rw [tested]
    exact live
  have unchanged : (step testStatus cpu).mem = cpu.mem := by rw [tested]; rfl
  have done := (reader_decision_effect cpu live target).1
  exact .step (retireAt checked_control.2.2.1 loaded pc live active rfl)
    (.step (retireAt checked_control.2.2.2.1 (unchanged.symm ▸ loaded) nextPc active done rfl) (.done _))

def inputTrace (cpu : Cpu) : List (List Access) :=
  let length := step loadDeclared cpu
  let consumed := step loadConsumed length
  [observes loadDeclared loadDeclared.len cpu, observes loadConsumed loadConsumed.len length,
    observes loadCapacity loadCapacity.len consumed]

theorem replay_limits {base : Val} {cpu : Cpu} (live : cpu.ms = none)
    (pc : cpu.rip = base + 46#64) (loaded : ImageLoaded base cpu.mem) :
    Path base (inputTrace cpu) cpu (limitInputs cpu) := by
  let length := step loadDeclared cpu
  let consumed := step loadConsumed length
  have declared := loadDeclared_effect cpu live
  have scan : length.ms = none := by unfold length; rw [declared]; exact live
  have used := loadConsumed_effect length scan
  have active : consumed.ms = none := by unfold consumed; rw [used]; exact scan
  have lengthMemory : length.mem = cpu.mem := by unfold length; rw [declared]; rfl
  have consumedMemory : consumed.mem = length.mem := by unfold consumed; rw [used]; rfl
  have lengthPC : length.rip = base + 51#64 := by
    unfold length
    rw [declared]
    change cpu.rip + 5#64 = _
    rw [pc]
    exact offset_add base 46 5
  have consumedPC : consumed.rip = base + 56#64 := by
    unfold consumed
    rw [used]
    change length.rip + 5#64 = _
    rw [lengthPC]
    exact offset_add base 51 5
  exact .step (retireAt checked_spans.1 loaded pc live scan rfl)
    (.step (retireAt checked_spans.2.1 (lengthMemory.symm ▸ loaded) lengthPC scan active rfl)
      (.step (retireAt checked_control.2.2.2.2.1 ((consumedMemory.trans lengthMemory).symm ▸ loaded)
        consumedPC active (limits_effect cpu live).1 rfl) (.done _)))

def fixedTrace (cpu : Cpu) : List (List Access) :=
  [observes removeHeader removeHeader.len cpu, observes rejectHeader rejectHeader.len (step removeHeader cpu)]

theorem replay_fixed {base : Val} {cpu : Cpu} (live : cpu.ms = none)
    (pc : cpu.rip = base + 59#64) (loaded : ImageLoaded base cpu.mem)
    (target : canonical (cpu.rip + 73#64) = true) :
    Path base (fixedTrace cpu) cpu (fixedDecision cpu) := by
  have subtracted := removeHeader_effect cpu live
  have nextPc : (step removeHeader cpu).rip = base + 63#64 := by
    rw [subtracted]
    change cpu.rip + 4#64 = _
    rw [pc]
    exact offset_add base 59 4
  have active : (step removeHeader cpu).ms = none := by rw [subtracted]; exact live
  have unaffected : (step removeHeader cpu).mem = cpu.mem := by rw [subtracted]; rfl
  have done := (fixed_decision_effect cpu live target).1
  exact .step (retireAt checked_control.2.2.2.2.2.1 loaded pc live active rfl)
    (.step (retireAt checked_control.2.2.2.2.2.2.1 (unaffected.symm ▸ loaded) nextPc active done rfl) (.done _))

def lengthTrace (cpu : Cpu) : List (List Access) :=
  [observes testLength testLength.len cpu, observes rejectLength rejectLength.len (step testLength cpu)]

theorem replay_length {base : Val} {cpu : Cpu} (live : cpu.ms = none)
    (pc : cpu.rip = base + 65#64) (loaded : ImageLoaded base cpu.mem)
    (target : canonical (cpu.rip + 67#64) = true) :
    Path base (lengthTrace cpu) cpu (lengthDecision cpu) := by
  have compared := testLength_effect cpu live
  have nextPc : (step testLength cpu).rip = base + 68#64 := by
    rw [compared]
    change cpu.rip + 3#64 = _
    rw [pc]
    exact offset_add base 65 3
  have active : (step testLength cpu).ms = none := by rw [compared]; exact live
  have unaffected : (step testLength cpu).mem = cpu.mem := by rw [compared]; rfl
  have done := (length_decision_effect cpu live target).1
  exact .step (retireAt checked_control.2.2.2.2.2.2.2.1 loaded pc live active rfl)
    (.step (retireAt checked_control.2.2.2.2.2.2.2.2.1 (unaffected.symm ▸ loaded) nextPc active done rfl) (.done _))

end Snappy.Uncompress.X86_64

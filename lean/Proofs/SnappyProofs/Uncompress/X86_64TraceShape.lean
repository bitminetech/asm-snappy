import SnappyProofs.Uncompress.X86_64Core

namespace Snappy.Uncompress.X86_64

open X86
open Snappy.ReadLength.X86_64 (Access CallState fetchEvent pureEvents)
open Snappy.GetUncompressedLength.X86_64 (testStatus testStatus_effect)

def guardRows (s : Invocation) : List (List Access) :=
  pureEvents s.place.code [(41,3),(44,2)] ++
    match SnappyReference.readLength s.place.bytes with
    | none => []
    | some _ =>
      [fetchEvent s.place.code 46 5 ++ [⟨.read, s.place.slot 24, 8⟩],
       fetchEvent s.place.code 51 5 ++ [⟨.read, s.place.slot 32, 8⟩],
       fetchEvent s.place.code 56 3 ++ [⟨.read, s.place.output, 8⟩]] ++
      pureEvents s.place.code [(59,4),(63,2)] ++
      if s.place.capacity < 24 then [] else pureEvents s.place.code [(65,3),(68,2)]

set_option maxHeartbeats 2800000 in
set_option linter.unusedSimpArgs false in
theorem guard_trace_shape {s : Invocation} {reader : CallState} {after : Cpu} {count : Nat} {t g}
    (entry : Entry s) (read : ReadTransition s reader count t) (guard : GuardRun s reader after g) :
    g = guardRows s := by
  rw [guard.shape]
  let checked := readerDecision reader.cpu
  let inputs := limitInputs checked
  let fixed := fixedDecision inputs
  obtain ⟨sp, out, pc⟩ := readerKeepsAddresses entry read.abi
  have live := read.live.2.2.2.1
  have checkShape : readerCheckTrace reader.cpu = pureEvents s.place.code [(41,3),(44,2)] := by
    unfold readerCheckTrace
    rw [testStatus_effect _ live]
    simp [observes, pureEvents, fetchEvent, Snappy.GetUncompressedLength.X86_64.observes,
      Snappy.ReadLength.X86_64.instrAccesses, testStatus, skipOnReaderError, Cpu.undefBit, Cpu.setRip,
      Cpu.setFlags, pc, BitVec.add_assoc]
  unfold guardTraceExpected guardRows
  rw [checkShape]
  cases parsed : SnappyReference.readLength s.place.bytes with
  | none => rfl
  | some result =>
    obtain ⟨n, used⟩ := result
    obtain ⟨status, _, _⟩ := readerValues entry parsed read.reference
    have branchTarget : canonical (reader.cpu.rip + 96#64) = true := by
      rw [pc]
      simpa [BitVec.add_assoc] using entry.layout.wrapperValid.2 137 (by change 137 < 143; decide)
    have branch := reader_decision_effect _ live branchTarget
    have checkPC : checked.rip = s.place.code + 46#64 := by
      rw [show checked.rip = _ from branch.2.1, status, ite_eq_left rfl, pc, BitVec.add_assoc]
      rfl
    have checkSp : checked.regs.rsp = s.place.slot 8 := (congrArg Regs.rsp branch.2.2.1).trans sp
    have checkOut : checked.regs.rbx = s.place.output := (congrArg Regs.rbx branch.2.2.1).trans out
    have measured := limits_effect checked branch.1
    have measurePC : inputs.rip = s.place.code + 59#64 := by
      rw [show inputs.rip = _ from measured.2.1, checkPC, BitVec.add_assoc]
      rfl
    have inputShape : inputTrace checked =
        [fetchEvent s.place.code 46 5 ++ [⟨.read, s.place.slot 24, 8⟩],
         fetchEvent s.place.code 51 5 ++ [⟨.read, s.place.slot 32, 8⟩],
         fetchEvent s.place.code 56 3 ++ [⟨.read, s.place.output, 8⟩]] := by
      let measured := step loadDeclared checked
      have l := loadDeclared_effect checked branch.1
      have liveMeasured : measured.ms = none := by unfold measured; rw [l]; exact branch.1
      have c := loadConsumed_effect measured liveMeasured
      change [observes loadDeclared loadDeclared.len checked,
        observes loadConsumed loadConsumed.len measured,
        observes loadCapacity loadCapacity.len (step loadConsumed measured)] = _
      rw [c, show measured = _ from l]
      simp [observes, Snappy.GetUncompressedLength.X86_64.observes, Snappy.ReadLength.X86_64.instrAccesses,
        loadDeclared, loadConsumed, loadCapacity, stackOperand, fetchEvent, Cpu.setRip, Cpu.setReg, Regs.set,
        Ea.addr, Ea.offset, Regs.get, checkPC, checkSp, checkOut, slot_add s.place 8 16, slot_add s.place 8 24,
        BitVec.add_assoc]
    have firstShape : fixedTrace inputs = pureEvents s.place.code [(59,4),(63,2)] := by
      have liveInputs : inputs.ms = none := measured.1
      unfold fixedTrace
      rw [removeHeader_effect inputs liveInputs]
      simp [observes, Snappy.GetUncompressedLength.X86_64.observes, Snappy.ReadLength.X86_64.instrAccesses,
        removeHeader, rejectHeader, pureEvents, fetchEvent, Cpu.setRip, Cpu.setFlags, Cpu.setReg, measurePC, BitVec.add_assoc]
    change pureEvents s.place.code [(41,3),(44,2)] ++ (inputTrace checked ++ fixedTrace inputs ++ _) = _
    rw [inputShape, firstShape]
    by_cases short : s.place.capacity < 24
    · simp [short]
    · have inputMem : inputs.mem = reader.cpu.mem := measured.2.2.2.2.2.2.2.trans branch.2.2.2
      have inputOut : inputs.regs.rbx = s.place.output := measured.2.2.2.1.trans checkOut
      have number : inputs.regs.rdx.toNat = s.place.capacity := by
        rw [show inputs.regs.rdx = _ from measured.2.2.2.2.2.2.1, branch.2.2.2, checkOut,
          capacity_word entry read.reference, entry.capacityWord]
      have target : canonical (inputs.rip + 73#64) = true := by
        rw [measurePC]
        simpa [BitVec.add_assoc] using entry.layout.wrapperValid.2 132 (by change 132 < 143; decide)
      have fixedRun := fixed_decision_effect inputs measured.1 target
      have fixedPc : fixed.rip = s.place.code + 65#64 := by
        rw [show fixed.rip = _ from fixedRun.2.1, number, ite_eq_right short, measurePC, BitVec.add_assoc]
        rfl
      have last : lengthTrace fixed = pureEvents s.place.code [(65,3),(68,2)] := by
        unfold lengthTrace
        rw [testLength_effect fixed fixedRun.1]
        simp [observes, Snappy.GetUncompressedLength.X86_64.observes, Snappy.ReadLength.X86_64.instrAccesses,
          testLength, rejectLength, pureEvents, fetchEvent, Cpu.setRip, Cpu.setFlags, fixedPc, BitVec.add_assoc]
      change lengthTrace (fixedDecision (limitInputs (readerDecision reader.cpu))) = _ at last
      simp [short, last]

def preparationRows (s : Invocation) : List (List Access) :=
  [fetchEvent s.place.code 70 4 ++ [⟨.read, s.place.slot 8, 8⟩, ⟨.write, s.place.slot 8, 8⟩],
   fetchEvent s.place.code 74 5 ++ [⟨.read, s.place.slot 16, 8⟩, ⟨.write, s.place.slot 16, 8⟩],
   fetchEvent s.place.code 79 4,
   fetchEvent s.place.code 83 5 ++ [⟨.write, s.place.slot 24, 8⟩],
   fetchEvent s.place.code 88 5 ++ [⟨.write, s.place.slot 32, 8⟩],
   fetchEvent s.place.code 93 3, fetchEvent s.place.code 96 5,
   fetchEvent s.place.code 101 5 ++ [⟨.write, s.place.slot 0, 8⟩]]

set_option maxHeartbeats 2200000 in
set_option linter.unusedSimpArgs false in
theorem prepare_trace_shape {s : Invocation} {r : CallState} {before : Cpu} {n used : Nat}
    (entry : Entry s) (ready : GuardReady s r before n used)
    (reference : Snappy.ReadLength.X86_64.callReference (readerStart s) r) :
    preparationTrace before = preparationRows s := by
  have view (i : Fin 8) := prepare_snapshot entry ready reference i
  have localRow (i : Fin 8) :
      observes (decoderStep i.val) (decoderStep i.val).len (decoderPrefix before i.val) = (preparationRows s)[i.val]! := by
    have pos := (view i).pc
    have stack := (view i).stack
    have cases : i.val=0 ∨ i.val=1 ∨ i.val=2 ∨ i.val=3 ∨ i.val=4 ∨ i.val=5 ∨ i.val=6 ∨ i.val=7 := by
      have range := i.isLt
      omega
    rcases cases with k | k | k | k | k | k | k | k <;>
      rw [k] at pos stack ⊢ <;>
      simp [preparationRows, decoderPC, decoderStep, decoderInstructions, observes, pos, stack,
        Snappy.GetUncompressedLength.X86_64.observes, Snappy.ReadLength.X86_64.instrAccesses, fetchEvent,
        advanceInput, shrinkInput, locateOutput, storeOutputBase, storeOutputSize, setSourceSpan,
        setOutputSpan, decoderCall, stackOperand, Ea.addr, Ea.offset, Regs.get, Size.bytes, Placement.slot,
        BitVec.add_assoc, BitVec.sub_eq_add_neg] at *
  have rows (i : Nat) (inside : i < 8) :
      observes (decoderStep i) (decoderStep i).len (decoderPrefix before i) = (preparationRows s)[i]! :=
    localRow ⟨i, inside⟩
  unfold preparationTrace
  change [_, _, _, _, _, _, _, _] = _
  dsimp only
  rw [rows 0 (by decide), rows 1 (by decide), rows 2 (by decide), rows 3 (by decide),
    rows 4 (by decide), rows 5 (by decide), rows 6 (by decide), rows 7 (by decide)]
  rfl

theorem decoder_check_shape {base : Val} {cpu : Cpu} (pc : cpu.rip = base + 106#64) (live : cpu.ms = none) :
    decoderCheckTrace cpu = pureEvents base [(106,3),(109,2)] := by
  dsimp only [decoderCheckTrace]
  rw [testStatus_effect _ live]
  simp [pureEvents, fetchEvent, observes, Snappy.GetUncompressedLength.X86_64.observes,
    Snappy.ReadLength.X86_64.instrAccesses, testStatus, skipOnDecoderError, Cpu.undefBit, Cpu.setFlags,
    Cpu.setRip, pc, BitVec.add_assoc]

end Snappy.Uncompress.X86_64

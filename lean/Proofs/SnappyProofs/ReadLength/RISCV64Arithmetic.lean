import SnappyProofs.ReadLength.RISCV64ScalarSteps

noncomputable section

namespace Snappy.ReadLength.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 SnappyProofs.RISCV64Scalar

abbrev Slot := Nat × instruction

/-- Successful Sail retirement of the indicated decoded slots, independent
of the later instruction-memory fetch proof. -/
def DecodedPath : List Slot → RegisterMachine → RegisterMachine → Prop
  | [], start, finish => start = finish
  | (size, ins) :: tail, start, finish =>
    ∃ next, (retireScalar size ins).run start = .ok true next ∧ DecodedPath tail next finish

theorem DecodedPath.refl (m : RegisterMachine) : DecodedPath [] m m := rfl

theorem DecodedPath.step {size : Nat} {ins : instruction} {tail : List Slot}
    {m m' result : RegisterMachine} (retired : (retireScalar size ins).run m = .ok true m')
    (rest : DecodedPath tail m' result) : DecodedPath ((size, ins) :: tail) m result :=
  ⟨m', retired, rest⟩

theorem DecodedPath.append {a b : List Slot} {m n p : RegisterMachine}
    (head : DecodedPath a m n) (tail : DecodedPath b n p) : DecodedPath (a ++ b) m p := by
  induction a generalizing m with
  | nil => exact (show m = n from head).symm ▸ tail
  | cons slot _ ih =>
    obtain ⟨next, ran, remaining⟩ := head
    exact ⟨next, ran, ih remaining⟩

def setupSlots : List Slot :=
  [(2, .C_LI (0, .Regidx 14)), (2, .C_LI (0, .Regidx 15)), (2, .C_LI (0, .Regidx 16))]

theorem setupRun (m : RegisterMachine) (s : CPU) (h : RegistersAgree m s) :
    ∃ t v, DecodedPath setupSlots m t ∧ RegistersAgree t v ∧
      t.mem = m.mem ∧ SystemRegistersAgree m t ∧
      v.pc = s.pc + 6#64 ∧ v.reg 14 = 0 ∧ v.reg 15 = 0 ∧ v.reg 16 = 0 ∧
      v.reg 12 = s.reg 12 ∧ v.reg 13 = s.reg 13 ∧ v.reg 11 = s.reg 11 ∧ v.reg 1 = s.reg 1 := by
  let a := afterWrite m s 2 14 0
  let av := afterWriteView s 2 14 0
  have aAgree : RegistersAgree a av := afterWrite_agrees h 2 14 0
  let b := afterWrite a av 2 15 0
  let bv := afterWriteView av 2 15 0
  have bAgree : RegistersAgree b bv := afterWrite_agrees aAgree 2 15 0
  let c := afterWrite b bv 2 16 0
  let cv := afterWriteView bv 2 16 0
  have cAgree : RegistersAgree c cv := afterWrite_agrees bAgree 2 16 0
  have zero : ((0 : BitVec 6).signExtend 12).signExtend 64 = 0 := by decide +kernel
  have first := retireLoadImmediate m s h 14 0
  have second := retireLoadImmediate a av aAgree 15 0
  have third := retireLoadImmediate b bv bAgree 16 0
  rw [zero] at first second third
  have mem : c.mem = m.mem :=
    (afterWrite_mem b bv 2 16 0).trans ((afterWrite_mem a av 2 15 0).trans (afterWrite_mem m s 2 14 0))
  have system := (afterWrite_system m s 2 14 0).trans
    ((afterWrite_system a av 2 15 0).trans (afterWrite_system b bv 2 16 0))
  refine ⟨c, cv, .step first (.step second (.step third (.refl _))), cAgree, mem, system, ?_⟩
  simp (config := { decide := true }) [cv, bv, av, afterWriteView, CPU.reg, CPU.put, BitVec.add_assoc]

def combineSlots : List Slot := [
  (4, .ITYPE (127, .Regidx 17, .Regidx 5, .ANDI)),
  (4, .RTYPE (.Regidx 15, .Regidx 5, .Regidx 5, .SLL)),
  (4, .RTYPE (.Regidx 5, .Regidx 14, .Regidx 14, .OR)),
  (4, .ITYPE (128, .Regidx 0, .Regidx 6, .ADDI))
]

def newPayload (s : CPU) : Addr :=
  (s.reg 17 &&& (127 : Addr)) <<< ((s.reg 15).setWidth 6).toNat

/-- The successful payload arithmetic leaves the original unmasked byte
available for the continuation decision. -/
theorem combineRun (m : RegisterMachine) (s : CPU) (h : RegistersAgree m s) :
    ∃ t v, DecodedPath combineSlots m t ∧ RegistersAgree t v ∧
      t.mem = m.mem ∧ SystemRegistersAgree m t ∧
      v.pc = s.pc + 16#64 ∧ v.reg 14 = s.reg 14 ||| newPayload s ∧
      v.reg 17 = s.reg 17 ∧ v.reg 15 = s.reg 15 ∧ v.reg 16 = s.reg 16 ∧
      v.reg 6 = 128 ∧ v.reg 12 = s.reg 12 ∧ v.reg 13 = s.reg 13 ∧
      v.reg 11 = s.reg 11 ∧ v.reg 1 = s.reg 1 := by
  let masked := s.reg 17 &&& (127 : Addr)
  let a := afterWrite m s 4 5 masked
  let av := afterWriteView s 4 5 masked
  have aAgree : RegistersAgree a av := afterWrite_agrees h 4 5 masked
  let b := afterWrite a av 4 5 (newPayload s)
  let bv := afterWriteView av 4 5 (newPayload s)
  have bAgree : RegistersAgree b bv := afterWrite_agrees aAgree 4 5 (newPayload s)
  let c := afterWrite b bv 4 14 (s.reg 14 ||| newPayload s)
  let cv := afterWriteView bv 4 14 (s.reg 14 ||| newPayload s)
  have cAgree : RegistersAgree c cv := afterWrite_agrees bAgree 4 14 (s.reg 14 ||| newPayload s)
  let d := afterWrite c cv 4 6 128
  let dv := afterWriteView cv 4 6 128
  have dAgree : RegistersAgree d dv := afterWrite_agrees cAgree 4 6 128
  have first := retireITYPE m s h 5 17 127 .ANDI
  change (retireScalar 4 (.ITYPE (127, .Regidx 17, .Regidx 5, .ANDI))).run m =
    .ok true a at first
  have second := retireRTYPE a av aAgree 5 5 15 .SLL
  dsimp only at second
  have secondValue : av.reg 5 <<< ((av.reg 15).setWidth 6).toNat = newPayload s := by
    simp (config := { decide := true }) [av, afterWriteView, CPU.reg, CPU.put, newPayload, masked]
  rw [secondValue] at second
  have third := retireRTYPE b bv bAgree 14 14 5 .OR
  dsimp only at third
  have thirdValue : bv.reg 14 ||| bv.reg 5 = s.reg 14 ||| newPayload s := by
    simp (config := { decide := true }) [bv, av, afterWriteView, CPU.reg, CPU.put]
  rw [thirdValue] at third
  have fourth := retireITYPE c cv cAgree 6 0 128 .ADDI
  dsimp only at fourth
  have resultImm : cv.reg 0 + ((128 : BitVec 12).signExtend 64) = 128 := by
    rw [reg_zero]
    decide +kernel
  rw [resultImm] at fourth
  have mem : d.mem = m.mem :=
    (afterWrite_mem c cv 4 6 128).trans ((afterWrite_mem b bv 4 14 (s.reg 14 ||| newPayload s)).trans
      ((afterWrite_mem a av 4 5 (newPayload s)).trans (afterWrite_mem m s 4 5 masked)))
  have system := (afterWrite_system m s 4 5 masked).trans
    ((afterWrite_system a av 4 5 (newPayload s)).trans
      ((afterWrite_system b bv 4 14 (s.reg 14 ||| newPayload s)).trans (afterWrite_system c cv 4 6 128)))
  refine ⟨d, dv, .step first (.step second (.step third (.step fourth (.refl _)))), dAgree,
    mem, system, ?_⟩
  simp (config := { decide := true }) [dv, cv, bv, av, afterWriteView, CPU.reg, CPU.put, BitVec.add_assoc]

end Snappy.ReadLength.RISCV64

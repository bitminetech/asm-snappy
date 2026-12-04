import SnappyProofs.Uncompress.RISCV64Guard
import SnappyProofs.Uncompress.RISCV64DecoderEntry

noncomputable section

namespace Snappy.Uncompress.RISCV64

open LeanRV64D LeanRV64D.Functions SnappyProofs.RISCV64Scalar SnappyProofs.ARM64Memory
open Snappy.ReadLength.RISCV64 (Event Region containsOffset separatedPoint)

theorem originalCapacity {start : Invocation} (entry : Entry start) :
    (readerResultMemory start).read64 start.place.output = start.memory.read64 start.place.output := by
  apply read64_eq_of_cells
  intro i small
  have enclosed := containsOffset entry.outputValid (offset := i) (width := 1)
    (by change i + 1 ≤ max start.place.capacity 8; have := Nat.le_max_right start.place.capacity 8; omega)
    (by decide)
  have outside : ¬start.place.stack.contains (start.place.output + BitVec.ofNat 64 i) 1 := by
    intro overlap
    exact separatedPoint (entry.stackSeparate start.place.outputRegion (by simp)) overlap enclosed
  exact (resultCells entry outside).trans (beforeReaderMemoryOutside entry outside)

def guardTrace (p : Placement) (parsed : Bool) : List Event :=
  Snappy.ReadLength.RISCV64.site p.code 44 2 ::
    if parsed then guardFrontTrace p ++ capacityTrace p (decide (p.capacity < 24)) else []

inductive AfterGuard (start : Invocation) (cursor : Cursor start) : Prop where
  | corrupt (pc : cursor.cpu.pc = start.place.code + 118#64) (status : cursor.cpu.reg 10#5 = 2#64)
      (space : SnappyReference.readLength start.place.bytes = none)
  | short (n used : Nat) (pc : cursor.cpu.pc = start.place.code + 116#64)
      (length : SnappyReference.readLength start.place.bytes = some (n, used))
      (space : start.place.capacity < 24 + n)
  | ready (n used : Nat) (pc : cursor.cpu.pc = start.place.code + 68#64)
      (length : SnappyReference.readLength start.place.bytes = some (n, used))
      (space : 24 + n ≤ start.place.capacity)
      (declared : cursor.cpu.reg 7#5 = BitVec.ofNat 64 n)
      (consumed : cursor.cpu.reg 28#5 = BitVec.ofNat 64 used)
      (output : cursor.cpu.reg 9#5 = start.place.output)

set_option maxHeartbeats 2000000 in
theorem runGuard {start : Invocation} (entry : Entry start) {ready back : Cursor start} {steps trace}
    (returned : ReaderReturned start ready back steps trace) :
    ∃ after : Cursor start,
      Path start.place.code (guardTrace start.place (SnappyReference.readLength start.place.bytes).isSome)
        back.machine after.machine ∧ AfterGuard start after ∧ after.cpu.reg 2#5 = start.place.stack.base ∧
      after.memory = readerResultMemory start := by
  obtain ⟨status, read, c44, m44⟩ := readStatus entry back returned.pc
  have statusSP : status.cpu.reg 2#5 = start.place.stack.base := by
    rw [c44]
    exact returned.sp
  have statusOut : status.cpu.reg 9#5 = start.place.output := by
    rw [c44]
    exact returned.output
  have mStatus := m44.trans returned.memory
  cases parsed : SnappyReference.readLength start.place.bytes with
  | none =>
    have corrupt : back.cpu.reg 10#5 = 2#64 := by
      have := returned.status
      simpa [readerStatus, parsed] using this
    have pc118 : status.cpu.pc = start.place.code + 118#64 := by
      rw [c44, corrupt]
      rfl
    have status2 : status.cpu.reg 10#5 = 2#64 := by rw [c44]; exact corrupt
    exact ⟨status, .cons read (.empty _ _), .corrupt pc118 status2 parsed, statusSP, mStatus⟩
  | some outcome =>
    obtain ⟨n, used⟩ := outcome
    have ok : back.cpu.reg 10#5 = 0#64 := by
      have := returned.status
      simpa [readerStatus, parsed] using this
    have pc46 : status.cpu.pc = start.place.code + 46#64 := by
      rw [c44, ok]
      rfl
    obtain ⟨loaded, front, c54, m54⟩ := guardFront entry status pc46 statusOut statusSP
    have pc56 : loaded.cpu.pc = start.place.code + 56#64 := by
      rw [c54]
      simp [guardCPU, CPU.advance, pc_put, pc46, BitVec.add_assoc]
    have envelope : loaded.cpu.reg 6#5 = 24#64 := by simp [c54, guardCPU, reg_put]
    have capacity : (loaded.cpu.reg 5#5).toNat = start.place.capacity := by
      rw [c54]
      simpa [guardCPU, reg_put, mStatus, originalCapacity entry] using entry.capacityWord
    have nValue : loaded.cpu.reg 7#5 = BitVec.ofNat 64 n := by
      simp [c54, guardCPU, reg_put, mStatus, readerResultWord parsed]
    have usedValue : loaded.cpu.reg 28#5 = BitVec.ofNat 64 used := by
      simp [c54, guardCPU, reg_put, mStatus, readerUsedWord parsed]
    have outValue : loaded.cpu.reg 9#5 = start.place.output := by
      simp [c54, guardCPU, reg_put, statusOut]
    have stackValue : loaded.cpu.reg 2#5 = start.place.stack.base := by
      simp [c54, guardCPU, reg_put, statusSP]
    obtain ⟨after, compared, c64, m64⟩ := guardCapacity entry loaded pc56 envelope
    dsimp only at compared c64
    rw [capacity] at compared c64
    have stackFinal : after.cpu.reg 2#5 = start.place.stack.base := by
      rw [c64]
      by_cases shortage : start.place.capacity < 24
      · rw [decide_eq_true shortage]
        exact stackValue
      · rw [decide_eq_false shortage]
        change (loaded.cpu.put 5 (loaded.cpu.reg 5 - 24#64)).reg 2#5 = start.place.stack.base
        simpa [reg_put] using stackValue
    refine ⟨after, ?_, ?_, stackFinal, m64.trans (m54.trans mStatus)⟩
    · exact .cons read (front.append compared)
    · by_cases shortage : start.place.capacity < 24
      · have stop : after.cpu.pc = start.place.code + 116#64 := by
          rw [c64, decide_eq_true shortage]
          rfl
        exact .short n used stop parsed (by omega)
      · have smallWidth := (Snappy.ReadLength.reference_result_invariants parsed).1
        have nNat : (loaded.cpu.reg 7#5).toNat = n := by
          rw [nValue, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : n < 2 ^ 64)]
        have capNat : (loaded.cpu.reg 5#5 - 24#64).toNat = start.place.capacity - 24 := by
          have fit : (24#64).toNat ≤ (loaded.cpu.reg 5#5).toNat := by
            rw [capacity]
            change 24 ≤ start.place.capacity
            omega
          rw [BitVec.toNat_sub_of_le fit, capacity]
          rfl
        rw [decide_eq_false shortage, capNat, nNat] at c64
        by_cases small : start.place.capacity < 24 + n
        · have tooSmall : start.place.capacity - 24 < n := by omega
          have stop : after.cpu.pc = start.place.code + 116#64 := by
            rw [c64, decide_eq_true tooSmall]
            rfl
          exact .short n used stop parsed small
        · have enough : ¬start.place.capacity - 24 < n := by omega
          have next : after.cpu.pc = start.place.code + 68#64 := by
            rw [c64, decide_eq_false enough]
            rfl
          refine .ready n used next parsed (by omega) ?_ ?_ ?_
          · rw [c64]
            change (loaded.cpu.put 5 (loaded.cpu.reg 5 - 24#64)).reg 7#5 = BitVec.ofNat 64 n
            simpa [reg_put] using nValue
          · rw [c64]
            change (loaded.cpu.put 5 (loaded.cpu.reg 5 - 24#64)).reg 28#5 = BitVec.ofNat 64 used
            simpa [reg_put] using usedValue
          · rw [c64]
            change (loaded.cpu.put 5 (loaded.cpu.reg 5 - 24#64)).reg 9#5 = start.place.output
            simpa [reg_put] using outValue

end Snappy.Uncompress.RISCV64

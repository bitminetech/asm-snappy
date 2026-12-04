import SnappyProofs.Crc32c.ARM64Body
import SnappyProofs.Crc32c.ARM64ABI

namespace Snappy.Crc32c.ARM64

open Arm64
open SnappyProofs.Crc32c (linkedTableStep)

def Payload (mem : Memory) (start : BitVec 64) : List UInt8 → Prop
  | [] => True
  | byte :: rest => mem.canRead start 1 = true ∧
      mem.read8 start = byte.toBitVec ∧ Payload mem (start + 1#64) rest

structure LoopInput (base : BitVec 64) (s : State) (bytes : List UInt8) : Prop where
  loaded : ImageLoaded base s.mem
  running : s.status = .Running
  pc : s.pc = base + 16#64
  table : s.readReg64 .x4 = base + BitVec.ofNat 64 tableOffset
  endAt : (s.readReg64 .x3).toNat = (s.readReg64 .x2).toNat + bytes.length
  input : Payload s.mem (s.readReg64 .x2) bytes

def loopEvents (base sp start : Addr) (word : BitVec 32) : List UInt8 → List Event
  | [] => [site base 16 sp, site base 20 sp]
  | byte :: rest =>
    [site base 16 sp, site base 20 sp] ++ bodyEvents base sp start (lookupIndex word byte) ++
      loopEvents base sp (start + 1#64) (linkedTableStep word byte) rest

structure LoopOutput (base : BitVec 64) (initial final : State) (bytes : List UInt8)
    (trace : List Event) : Prop where
  path : Prefix base trace initial final
  count : trace.length = 8 * bytes.length + 2
  schedule : trace = loopEvents base initial.sp (initial.readReg64 .x2) (initial.readReg32 .x5) bytes
  pc : final.pc = base + 48#64
  status : final.status = initial.status
  mem : final.mem = initial.mem
  outputPtr : final.readReg64 .x1 = initial.readReg64 .x1
  link : final.readReg64 .lr = initial.readReg64 .lr
  sp : final.sp = initial.sp
  frame : callerView final = callerView initial
  crc : final.readReg32 .x5 = bytes.foldl linkedTableStep (initial.readReg32 .x5)

theorem body_preserves (base : Addr) (s : State) :
    callerView (runBody base s) = callerView s := by
  simp only [runBody, updateCRC, lookupWord, lookupState, takeByte, mixByte, tableIndex,
    State.writeReg32, callerView_setPC, callerView_advancePC, callerView_write2,
    callerView_write5, callerView_write6]

theorem tested_preserves (base : Addr) (s : State) :
    callerView (loopTest base (compareCursor s)) = callerView s := by
  simp only [loopTest, compareCursor, callerView_setPC, callerView_advancePC, callerView_setPState]

set_option maxHeartbeats 1000000 in
theorem loop {base : BitVec 64} {s : State} {bytes : List UInt8}
    (entry : LoopInput base s bytes) :
    ∃ final trace, LoopOutput base s final bytes trace := by
  induction bytes generalizing s with
  | nil =>
    let tested := compareCursor s
    have comparison := compare_cursor entry.loaded entry.running entry.pc
    have p5 : tested.pc = base + 20#64 := by
      change s.pc + 4#64 = _
      rw [entry.pc, BitVec.add_assoc]
      rfl
    have branch := branch_on_carry (s := tested) entry.loaded entry.running p5
    have carry : tested.pstate.c = true := by
      rw [carry_at_compare]
      exact decide_eq_true (by rw [entry.endAt, List.length_nil, Nat.add_zero]; exact Nat.le_refl _)
    let final := loopTest base tested
    have endPC : final.pc = base + 48#64 := by
      simp only [final, loopTest, State.setPC, carry, ite_true]
    refine ⟨final, _, ⟨.next (beforeReturn entry.pc (by decide)) comparison
      (.next (beforeReturn p5 (by decide)) branch (.refl _)), rfl, ?_,
      endPC, rfl, rfl, rfl, rfl, rfl, tested_preserves base s, rfl⟩⟩
    rw [observed_at entry.pc, observed_at p5]
    rfl
  | cons byte rest ih =>
    let tested := compareCursor s
    have comparison := compare_cursor entry.loaded entry.running entry.pc
    have p5 : tested.pc = base + 20#64 := by
      change s.pc + 4#64 = _
      rw [entry.pc, BitVec.add_assoc]
      rfl
    have branch := branch_on_carry (s := tested) entry.loaded entry.running p5
    have carry : tested.pstate.c = false := by
      rw [carry_at_compare, entry.endAt, List.length_cons]
      exact decide_eq_false (by omega)
    let atBody := loopTest base tested
    have p6 : atBody.pc = base + 24#64 := by
      simp only [atBody, loopTest, State.setPC, carry, Bool.false_eq_true, ite_false]
    obtain ⟨byteRead, byteValue, suffix⟩ := entry.input
    have body := body_steps (s := atBody) entry.loaded entry.running p6 entry.table byteRead
    let after := runBody base atBody
    have advanced : after.readReg64 .x2 = s.readReg64 .x2 + 1#64 := body_advance base atBody
    have endAt : (after.readReg64 .x3).toNat = (after.readReg64 .x2).toNat + rest.length := by
      have bound := (s.readReg64 .x3).isLt
      rw [entry.endAt, List.length_cons] at bound
      rw [advanced, BitVec.toNat_add]
      change (s.readReg64 .x3).toNat = ((s.readReg64 .x2).toNat + 1) % 2^64 + rest.length
      rw [Nat.mod_eq_of_lt (by omega), entry.endAt, List.length_cons]
      omega
    have readSuffix : Payload after.mem (after.readReg64 .x2) rest := by
      rw [advanced]
      exact suffix
    have next : LoopInput base after rest := ⟨entry.loaded, entry.running, rfl, entry.table, endAt, readSuffix⟩
    obtain ⟨final, tail, result⟩ := ih next
    have actualByte : payloadByte atBody = byte := by
      change UInt8.ofBitVec (s.mem.read8 (s.readReg64 .x2)) = byte
      rw [byteValue, UInt8.ofBitVec_toBitVec]
    refine ⟨final, _, ⟨.next (beforeReturn entry.pc (by decide)) comparison
      (.next (beforeReturn p5 (by decide)) branch (body.join result.path)), ?_, ?_,
      result.pc, result.status, result.mem, result.outputPtr, result.link, result.sp,
      result.frame.trans ((body_preserves base atBody).trans (tested_preserves base s)), ?_⟩⟩
    · simp only [List.length_cons, List.length_append, bodyTrace, result.count, List.length_nil]
      omega
    · rw [observed_at entry.pc, observed_at p5, body_trace p6 entry.table, result.schedule,
        advanced, body_result, actualByte]
      rfl
    · rw [result.crc, List.foldl_cons, body_result, actualByte]
      rfl

end Snappy.Crc32c.ARM64

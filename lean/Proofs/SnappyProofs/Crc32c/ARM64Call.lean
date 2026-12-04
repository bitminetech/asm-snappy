import SnappyProofs.Crc32c.ARM64Setup
import SnappyProofs.Crc32c.ARM64Loop
import SnappyProofs.Crc32c.ARM64Finish

namespace Snappy.Crc32c.ARM64

open Arm64

def descriptor (s : State) : Addr := s.readReg64 .x0

def output (s : State) : Addr := s.readReg64 .x1

def cursor (s : State) : Addr := s.mem.read64 (descriptor s)

def count (s : State) : Addr := s.mem.read64 (descriptor s + 8#64)

structure CallInput (s : State) (bytes : ByteArray) : Prop where
  loaded : ImageLoaded s.pc s.mem
  running : s.status = .Running
  descriptorFirst : s.mem.canRead (descriptor s) 8 = true
  descriptorSecond : s.mem.canRead (descriptor s + 8#64) 8 = true
  extent : bytes.size = (count s).toNat
  noWrap : (cursor s).toNat + bytes.size < 2^64
  payload : Payload s.mem (cursor s) bytes.data.toList
  writable : s.mem.canWrite (output s) 8 = true
  outsideCode : CodeOutputDisjoint s.pc (output s)
  outsideTable : TableOutputDisjoint s.pc (output s)

def schedule (s : State) (bytes : ByteArray) : List Event :=
  entryEvents s.pc s.sp (descriptor s) ++
    (loopEvents s.pc s.sp (cursor s) 0xffffffff#32 bytes.data.toList ++
      returnEvents s.pc s.sp (output s))

private theorem entry_preserves (base : Addr) (s : State) :
    callerView (enterLoop base s) = callerView s := by
  simp only [enterLoop, initCRC, setTable, setEnd, loadSpan, State.writeReg32,
    callerView_advancePC, callerView_write2, callerView_write3, callerView_write4,
    callerView_write5]

private theorem complementCRC_preserves (s : State) : callerView (complementCRC s) = callerView s := by
  simp only [complementCRC, State.writeReg32, callerView_advancePC, callerView_write5]

private theorem rotateCRC_preserves (s : State) : callerView (rotateCRC s) = callerView s := by
  simp only [rotateCRC, State.writeReg32, callerView_advancePC, callerView_write5]

private theorem lowMask_preserves (s : State) : callerView (lowMask s) = callerView s := by
  simp only [lowMask, State.writeReg32, callerView_advancePC, callerView_write6]

private theorem highMask_preserves (s : State) : callerView (highMask s) = callerView s := by
  simp only [highMask, State.writeReg32, callerView_advancePC, callerView_write6]

private theorem addMask_preserves (s : State) : callerView (addMask s) = callerView s := by
  simp only [addMask, State.writeReg32, callerView_advancePC, callerView_write5]

private theorem storeDigest_preserves (s : State) : callerView (storeDigest s) = callerView s := by
  simp only [storeDigest, callerView_advancePC, callerView_setMem]

private theorem markSuccess_preserves (s : State) : callerView (markSuccess s) = callerView s := by
  simp only [markSuccess, callerView_advancePC, callerView_write0]

private theorem mask_preserves (s : State) : callerView (maskedState s) = callerView s := by
  unfold maskedState
  rw [addMask_preserves, highMask_preserves, lowMask_preserves, rotateCRC_preserves,
    complementCRC_preserves]

private theorem return_preserves (s : State) : callerView (finishState s) = callerView s := by
  unfold finishState
  rw [callerView_setPC, markSuccess_preserves, storeDigest_preserves, mask_preserves]

structure CallResult (s final : State) (bytes : ByteArray) (trace : List Event) : Prop where
  ran : Run s.pc trace s final
  count : trace.length = 8 * bytes.size + 14
  schedule : trace = ARM64.schedule s bytes
  status : final.status = .Running
  link : final.pc = s.readReg64 .lr
  retval : final.readReg64 .x0 = 0
  outputPtr : final.readReg64 .x1 = s.readReg64 .x1
  sp : final.sp = s.sp
  frame : callerView final = callerView s
  mem : final.mem = s.mem.write64 (output s)
    ((EthLib.Networking.Snappy.maskedCrc bytes).toBitVec.setWidth 64)

set_option maxHeartbeats 1000000 in
theorem call {s : State} {bytes : ByteArray} (entry : CallInput s bytes) :
    ∃ final trace, CallResult s final bytes trace := by
  let base := s.pc
  let started := enterLoop base s
  have initial := prologue entry.loaded entry.running rfl entry.descriptorFirst entry.descriptorSecond
  have p : started.pc = base + 16#64 := by
    change s.pc + 4#64 + 4#64 + 4#64 + 4#64 = base + 16#64
    rw [BitVec.add_assoc, BitVec.add_assoc, BitVec.add_assoc]
    rfl
  have extent : (started.readReg64 .x3).toNat = (started.readReg64 .x2).toNat + bytes.data.toList.length := by
    change ((cursor s + count s).toNat) = (cursor s).toNat + bytes.data.toList.length
    rw [BitVec.toNat_add, ← entry.extent, Nat.mod_eq_of_lt entry.noWrap]
    simp only [Array.length_toList]
    rfl
  have ready : LoopInput base started bytes.data.toList :=
    ⟨entry.loaded, entry.running, p, rfl, extent, entry.payload⟩
  obtain ⟨done, during, reached⟩ := loop ready
  have mem : done.mem = s.mem := reached.mem
  have status : done.status = .Running := reached.status.trans entry.running
  have ptr : done.readReg64 .x1 = output s := reached.outputPtr
  have suffixLoaded : ImageLoaded base done.mem := mem.symm ▸ entry.loaded
  have writable : done.mem.canWrite (done.readReg64 .x1) 8 = true := by
    rw [mem, ptr]
    exact entry.writable
  have completes := suffix suffixLoaded status reached.pc writable
    (ptr.symm ▸ entry.outsideCode) (ptr.symm ▸ entry.outsideTable)
  let final := finishState done
  have ran := initial.complete (reached.path.complete completes)
  refine ⟨final, _, ⟨ran, ?_, ?_, status, reached.link, rfl, ptr, reached.sp,
    (return_preserves done).trans (reached.frame.trans (entry_preserves base s)), ?_⟩⟩
  · simp only [List.length_append, prologueTrace, suffixTrace, reached.count, List.length_cons,
      List.length_nil, Array.length_toList]
    change 4 + (8 * bytes.size + 2 + 8) = 8 * bytes.size + 14
    omega
  · dsimp only [schedule]
    rw [prologue_trace (base := s.pc) (s := s) rfl, reached.schedule, suffix_trace reached.pc,
      reached.sp, ptr]
    rfl
  · rw [finish_memory, mem, ptr, reached.crc]
    change s.mem.write64 (output s) ((SnappyProofs.Crc32c.maskWord
      (bytes.data.toList.foldl SnappyProofs.Crc32c.linkedTableStep 0xffffffff#32)).setWidth 64) = _
    rw [SnappyProofs.Crc32c.linked_table_maskedCrc]

end Snappy.Crc32c.ARM64

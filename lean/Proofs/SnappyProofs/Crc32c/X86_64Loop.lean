import SnappyProofs.Crc32c.X86_64Iteration

namespace Snappy.Crc32c.X86_64

open X86
open SnappyProofs.Crc32c (linkedTableStep)

def Payload (memory : Mem) (cursor : Val) : List UInt8 → Prop
  | [] => True
  | byte :: tail => memory.read cursor = byte.toBitVec ∧ Payload memory (cursor + 1#64) tail

structure Ready (base : Val) (s : Cpu) (bytes : List UInt8) : Prop where
  loaded : ImageLoaded base s.mem
  live : s.ms = none
  pc : s.rip = base + 22#64
  loopTarget : canonical (base + 22#64) = true
  exitTarget : canonical (base + 52#64) = true
  endAt : s.regs.r8.toNat = s.regs.rdx.toNat + bytes.length
  table : s.regs.r9 = base + BitVec.ofNat 64 tableOffset
  payload : Payload s.mem s.regs.rdx bytes

def guardTrace (s : Cpu) : List Event :=
  [observed s sites[5]!, observed (compareCursor s) sites[6]!]

structure GuardResult (base : Val) (s : Cpu) : Prop where
  path : Prefix base (guardTrace s) s (branch s)
  exit : (branch s).rip =
    if s.regs.r8.toNat ≤ s.regs.rdx.toNat then base + 52#64 else base + 27#64
  regs : (branch s).regs = s.regs
  live : (branch s).ms = s.ms
  mem : (branch s).mem = s.mem
  frame : callerView (branch s) = callerView s
  oracle : (branch s).oracle = s.oracle

theorem guard {base : Val} {s : Cpu}
    (loaded : ImageLoaded base s.mem) (live : s.ms = none) (pc : s.rip = base + 22#64)
    (exitTarget : canonical (base + 52#64) = true) : GuardResult base s := by
  have first := linear_steps (index := 5) (n := 1) loaded live pc (by decide)
    (fun i low high => by
      have same : i = 5 := by omega
      subst i
      decide)
  have next : (compareCursor s).rip = base + 25#64 := first.pc
  have fetched := retireAt (s := compareCursor s) ⟨6, by decide⟩ (first.mem.symm ▸ loaded) next
  have target : canonical (s.rip + 30#64) = true := by
    rw [pc, BitVec.add_assoc]
    exact exitTarget
  have taken := branch_result s live target
  have preservedRegs := congrArg Cpu.regs taken
  have preservedStatus := congrArg Cpu.ms taken
  have preservedMem := congrArg Cpu.mem taken
  have preservedOracle := congrArg Cpu.oracle taken
  refine ⟨first.path.join (.next (by decide) fetched (.refl _)), ?_,
    preservedRegs, preservedStatus, preservedMem, ?_, preservedOracle⟩
  · rw [taken]
    change s.rip + (if s.regs.r8.toNat ≤ s.regs.rdx.toNat then 30#64 else 5#64) = _
    rw [pc]
    split <;> simp [BitVec.add_assoc]
  · rw [taken]
    rfl

def guardEvents (base stack : Val) : List Event :=
  [siteEvent base stack 22 3, siteEvent base stack 25 2]

theorem guard_trace {base : Val} {s : Cpu} (live : s.ms = none) (pc : s.rip = base + 22#64) :
    guardTrace s = guardEvents base s.regs.rsp := by
  simp [guardTrace, guardEvents, siteEvent, observed, sites, compare_result s live, pc, BitVec.add_assoc]

def loopEvents (base stack cursor : Val) (word : Word) : List UInt8 → List Event
  | [] => guardEvents base stack
  | byte :: rest => guardEvents base stack ++ bodyEvents base stack cursor (byteIndex word byte) ++
      loopEvents base stack (cursor + 1#64) (linkedTableStep word byte) rest

structure LoopResult (base : Val) (s final : Cpu) (trace : List Event) (bytes : List UInt8) : Prop where
  path : Prefix base trace s final
  length : trace.length = 10 * bytes.length + 2
  schedule : trace = loopEvents base s.regs.rsp s.regs.rdx (s.regs.rax.setWidth 32) bytes
  pc : final.rip = base + 52#64
  live : final.ms = none
  mem : final.mem = s.mem
  stack : final.regs.rsp = s.regs.rsp
  frame : callerView final = callerView s
  oracleBits : final.oracle.bits = s.oracle.bits
  oracleCount : final.oracle.cursor = s.oracle.cursor + 6 * bytes.length
  crc : final.regs.rax.setWidth 32 = bytes.foldl linkedTableStep (s.regs.rax.setWidth 32)

set_option maxHeartbeats 1000000 in
theorem loop {base : Val} {s : Cpu} {bytes : List UInt8} (ready : Ready base s bytes) :
    ∃ final trace, LoopResult base s final trace bytes := by
  induction bytes generalizing s with
  | nil =>
    have tested := guard ready.loaded ready.live ready.pc ready.exitTarget
    have reached : s.regs.r8.toNat ≤ s.regs.rdx.toNat := by
      rw [ready.endAt, List.length_nil, Nat.add_zero]
      exact Nat.le_refl _
    refine ⟨branch s, guardTrace s, tested.path, rfl, ?_, ?_, tested.live.trans ready.live, tested.mem,
      congrArg Regs.rsp tested.regs, tested.frame, congrArg Oracle.bits tested.oracle,
      congrArg Oracle.cursor tested.oracle, ?_⟩
    · exact guard_trace ready.live ready.pc
    · simp only [tested.exit, reached, ite_true]
    · rw [tested.regs]
      rfl
  | cons byte rest ih =>
    have tested := guard ready.loaded ready.live ready.pc ready.exitTarget
    have notDone : ¬s.regs.r8.toNat ≤ s.regs.rdx.toNat := by
      rw [ready.endAt, List.length_cons]
      omega
    have readPC : (branch s).rip = base + 27#64 := by
      simp only [tested.exit, notDone, ite_false]
    have body := iteration (s := branch s) (tested.mem.symm ▸ ready.loaded)
      (tested.live.trans ready.live) readPC (by rw [tested.regs]; exact ready.table) ready.loopTarget
    let done := bodyState (branch s)
    have progress : done.regs.rdx = s.regs.rdx + 1#64 := by
      rw [body.cursor, tested.regs]
    have mem : done.mem = s.mem := body.mem.trans tested.mem
    have endReg : done.regs.r8 = s.regs.r8 := by
      rw [body.limit, tested.regs]
    have tailEnd : done.regs.r8.toNat = done.regs.rdx.toNat + rest.length := by
      have bound := s.regs.r8.isLt
      rw [ready.endAt, List.length_cons] at bound
      rw [endReg, progress, BitVec.toNat_add]
      change s.regs.r8.toNat = (s.regs.rdx.toNat + 1) % 2^64 + rest.length
      rw [Nat.mod_eq_of_lt (by omega), ready.endAt, List.length_cons]
      omega
    have stillReady : Ready base done rest := ⟨mem.symm ▸ ready.loaded, body.live, body.pc,
      ready.loopTarget, ready.exitTarget, tailEnd, by rw [body.table, tested.regs]; exact ready.table,
      by rw [mem, progress]; exact ready.payload.2⟩
    obtain ⟨final, trace, finished⟩ := ih stillReady
    have byteValue : payloadByte (branch s) = byte := by
      unfold payloadByte
      rw [tested.mem, tested.regs, ready.payload.1, UInt8.ofBitVec_toBitVec]
    have branchLoaded : ImageLoaded base (branch s).mem := tested.mem.symm ▸ ready.loaded
    have branchLive : (branch s).ms = none := tested.live.trans ready.live
    have branchTable : (branch s).regs.r9 = base + BitVec.ofNat 64 tableOffset := by
      rw [tested.regs]
      exact ready.table
    have bodyEvent := body_trace branchLoaded branchLive readPC branchTable
    refine ⟨final, _, tested.path.join (body.path.join finished.path), ?_, ?_, finished.pc,
      finished.live, finished.mem.trans mem, finished.stack.trans (body.stack.trans (congrArg Regs.rsp tested.regs)),
      finished.frame.trans (body.frame.trans tested.frame),
      finished.oracleBits.trans (body.oracleBits.trans (congrArg Oracle.bits tested.oracle)), ?_, ?_⟩
    · simp only [List.length_append, bodyTrace, linearTrace, guardTrace, List.length_cons, List.length_nil,
        finished.length]
      omega
    · rw [guard_trace ready.live ready.pc, bodyEvent, finished.schedule, progress, body.remainder,
        body.stack, tested.regs, byteValue]
      simp only [loopEvents, List.append_assoc, BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64), BitVec.setWidth_eq]
    · rw [finished.oracleCount, body.oracleCount, tested.oracle, List.length_cons]
      omega
    · rw [finished.crc, body.remainder]
      simp only [List.foldl_cons, BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64),
        BitVec.setWidth_eq, tested.regs, byteValue]

end Snappy.Crc32c.X86_64

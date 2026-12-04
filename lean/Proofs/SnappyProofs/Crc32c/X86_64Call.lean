import SnappyProofs.Crc32c.X86_64Loop
import SnappyProofs.Crc32c.X86_64Return

namespace Snappy.Crc32c.X86_64

open X86

structure CallInput (s : Cpu) (bytes : ByteArray) : Prop where
  image : ImageLoaded s.rip s.mem
  live : s.ms = none
  repeatTarget : canonical (s.rip + 22#64) = true
  exitTarget : canonical (s.rip + 52#64) = true
  returnTarget : canonical (returnAddress s) = true
  extent : bytes.size = (lengthWord s).toNat
  noWrap : (startWord s).toNat + bytes.size < 2^64
  payload : Payload s.mem (startWord s) bytes.data.toList
  codeApart : SeparateOutput s.regs.rsi s.rip 68
  tableApart : SeparateOutput s.regs.rsi (s.rip + BitVec.ofNat 64 tableOffset) 1024
  stackApart : SeparateOutput s.regs.rsi s.regs.rsp 8

def entryEvents (base stack descriptor : Val) : List Event :=
  [siteEvent base stack 0 3 [⟨descriptor, 8⟩],
    siteEvent base stack 3 4 [⟨descriptor + 8#64, 8⟩], siteEvent base stack 7 3,
    siteEvent base stack 10 7, siteEvent base stack 17 5]

def schedule (s : Cpu) (bytes : ByteArray) : List Event :=
  entryEvents s.rip s.regs.rsp s.regs.rdi ++
    (loopEvents s.rip s.regs.rsp (startWord s) 0xffffffff#32 bytes.data.toList ++
      suffixEvents s.rip s.regs.rsp s.regs.rsi)

set_option linter.unusedSimpArgs false in
theorem entry_trace (s : Cpu) (image : ImageLoaded s.rip s.mem) (live : s.ms = none) :
    linearTrace 0 5 s = entryEvents s.rip s.regs.rsp s.regs.rdi := by
  have phase (n : Nat) (fits : n ≤ 5) : LinearResult s.rip 0 n s :=
    linear_steps image live (by change s.rip = s.rip + 0#64; simp) (by change 0 + n < 21; omega)
      (fun i low high => by
        obtain rfl | rfl | rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
        all_goals decide)
  have a := phase 1 (by decide)
  have b := phase 2 (by decide)
  have c := phase 3 (by decide)
  have d := phase 4 (by decide)
  have descriptor := congrArg (fun state : Cpu => state.regs.rdi) a.frame
  change (linearState 0 1 s).regs.rdi = s.regs.rdi at descriptor
  change [observed s sites[0]!, observed (linearState 0 1 s) sites[1]!,
    observed (linearState 0 2 s) sites[2]!, observed (linearState 0 3 s) sites[3]!,
    observed (linearState 0 4 s) sites[4]!] = _
  simp [entryEvents, siteEvent, observed, sites, a.pc, b.pc, c.pc, d.pc,
    a.stack, b.stack, c.stack, d.stack, descriptor, Ea.addr, Ea.offset, memArg, Regs.get, Size.bytes]

structure CallResult (s final : Cpu) (bytes : ByteArray) (trace : List Event) : Prop where
  path : Run s.rip trace s final
  length : trace.length = 10 * bytes.size + 13
  schedule : trace = X86_64.schedule s bytes
  pc : final.rip = returnAddress s
  live : final.ms = none
  mem : final.mem = s.mem.writeSize .q s.regs.rsi
    ((EthLib.Networking.Snappy.maskedCrc bytes).toBitVec.setWidth 64)
  stack : final.regs.rsp = s.regs.rsp + 8#64
  status : final.regs.rax = 0
  frame : callerView final = callerView s
  oracleBits : final.oracle.bits = s.oracle.bits
  oracleCount : final.oracle.cursor = s.oracle.cursor + 6 * bytes.size + 2

set_option maxHeartbeats 1000000 in
theorem call {s : Cpu} {bytes : ByteArray} (entry : CallInput s bytes) :
    ∃ final trace, CallResult s final bytes trace := by
  let started := enterLoop s
  have setup := enter_result s entry.live
  have initial := linear_steps (s := s) (index := 0) (n := 5) entry.image entry.live
    (show s.rip = s.rip + 0#64 by simp) (by decide)
    (fun i lo hi => by
      obtain rfl | rfl | rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
      all_goals decide)
  have startImage : ImageLoaded s.rip started.mem := setup.mem.symm ▸ entry.image
  have startEnd : started.regs.r8.toNat = started.regs.rdx.toNat + bytes.data.toList.length := by
    change (enterLoop s).regs.r8.toNat = (enterLoop s).regs.rdx.toNat + bytes.data.toList.length
    rw [setup.finish, setup.cursor, BitVec.toNat_add, ← entry.extent, Nat.mod_eq_of_lt entry.noWrap]
    simp only [Array.length_toList]
    rfl
  have starts : Payload started.mem started.regs.rdx bytes.data.toList := by
    change Payload (enterLoop s).mem (enterLoop s).regs.rdx _
    rw [setup.mem, setup.cursor]
    exact entry.payload
  obtain ⟨done, body, iterated⟩ := loop (s := started)
    ⟨startImage, setup.live, setup.pc, entry.repeatTarget, entry.exitTarget, startEnd, setup.table, starts⟩
  have mem : done.mem = s.mem := iterated.mem.trans setup.mem
  have stack : done.regs.rsp = s.regs.rsp := iterated.stack.trans setup.stack
  have frame : callerView done = callerView s := iterated.frame.trans initial.frame
  have pointer : done.regs.rsi = s.regs.rsi := frame_output frame
  have finalImage : ImageLoaded s.rip done.mem := mem.symm ▸ entry.image
  have retWord : returnAddress done = returnAddress s := by
    unfold returnAddress
    rw [mem, stack]
  have target : canonical (returnAddress done) = true := retWord.symm ▸ entry.returnTarget
  have stackApart : SeparateOutput done.regs.rsi done.regs.rsp 8 := by
    rw [pointer, stack]
    exact entry.stackApart
  have ending := finish (s := done) finalImage iterated.live iterated.pc target
    (pointer.symm ▸ entry.codeApart) (pointer.symm ▸ entry.tableApart) stackApart
  let final := suffixState done
  have seed : started.regs.rax.setWidth 32 = 0xffffffff#32 := by
    change (enterLoop s).regs.rax.setWidth 32 = _
    rw [setup.remainder]
    rfl
  refine ⟨final, _, ⟨initial.path.complete (iterated.path.complete ending.path), ?_, ?_,
    ending.pc.trans retWord, ending.live, ?_, ?_, ending.status,
    ending.frame.trans frame, ending.oracleBits.trans (iterated.oracleBits.trans initial.oracleBits), ?_⟩⟩
  · simp only [List.length_append, suffixTrace, linearTrace, List.length_cons, List.length_nil,
      iterated.length, Array.length_toList]
    change 5 + (10 * bytes.size + 2 + (3 + 3)) = 10 * bytes.size + 13
    omega
  · have enteredStack : started.regs.rsp = s.regs.rsp := setup.stack
    have enteredCursor : started.regs.rdx = startWord s := setup.cursor
    unfold schedule
    rw [entry_trace s entry.image entry.live, iterated.schedule, ending.schedule, stack, pointer,
      enteredStack, enteredCursor, seed]
  · change (suffixState done).mem = _
    rw [ending.mem, iterated.crc, mem, pointer]
    rw [seed, SnappyProofs.Crc32c.linked_table_maskedCrc]
  · change (suffixState done).regs.rsp = _
    rw [ending.stack, stack]
  · change (suffixState done).oracle.cursor = _
    rw [ending.oracleCount, iterated.oracleCount]
    have initCursor : started.oracle.cursor = s.oracle.cursor := initial.oracleCount
    rw [initCursor, Array.length_toList]
    rfl

end Snappy.Crc32c.X86_64

import SnappyProofs.Crc32c.X86_64Body
import SnappyProofs.Crc32c.X86_64Linear

namespace Snappy.Crc32c.X86_64

open X86
open SnappyProofs.Crc32c (linkedTableStep)

def bodyState (s : Cpu) : Cpu := executeAt 14 (linearState 7 7 s)

def bodyTrace (s : Cpu) : List Event :=
  linearTrace 7 7 s ++ [observed (linearState 7 7 s) sites[14]!]

structure Iteration (base : Val) (s : Cpu) : Prop where
  path : Prefix base (bodyTrace s) s (bodyState s)
  pc : (bodyState s).rip = base + 22#64
  live : (bodyState s).ms = none
  mem : (bodyState s).mem = s.mem
  stack : (bodyState s).regs.rsp = s.regs.rsp
  frame : callerView (bodyState s) = callerView s
  oracleBits : (bodyState s).oracle.bits = s.oracle.bits
  oracleCount : (bodyState s).oracle.cursor = s.oracle.cursor + 6
  cursor : (bodyState s).regs.rdx = s.regs.rdx + 1#64
  table : (bodyState s).regs.r9 = s.regs.r9
  limit : (bodyState s).regs.r8 = s.regs.r8
  remainder : (bodyState s).regs.rax =
    (linkedTableStep (s.regs.rax.setWidth 32) (payloadByte s)).setWidth 64

private theorem indexed_seed (s : Cpu) (live : s.ms = none) :
    (chooseIndex s).regs.rax = s.regs.rax := by
  simp [chooseIndex, executeAt, sites, step, Cpu.stopped, live, wellFormed2, Operand.isMem,
    Cpu.writeOperand, Cpu.setReg, Cpu.setRip, Cpu.setFlags, Cpu.undefBit, Regs.set, memArg]

private theorem indexed_table (s : Cpu) (live : s.ms = none) :
    (chooseIndex s).regs.r9 = s.regs.r9 := by
  simp [chooseIndex, executeAt, sites, step, Cpu.stopped, live, wellFormed2, Operand.isMem,
    Cpu.writeOperand, Cpu.setReg, Cpu.setRip, Cpu.setFlags, Cpu.undefBit, Regs.set, memArg]

private theorem jump_back {base : Val} {s : Cpu}
    (pc : s.rip = base + 50#64) (live : s.ms = none)
    (target : canonical (base + 22#64) = true) :
    executeAt 14 s = {s with rip := base + 22#64} := by
  simp [executeAt, sites, step, Cpu.stopped, live, Cpu.setRipChecked, pc,
    BitVec.add_assoc, target]

private theorem final_body_fields {s after : Cpu} (shape : after = linearState 7 7 s)
    (live : s.ms = none) :
    after.regs.rdx = (chooseIndex s).regs.rdx ∧
      after.regs.r9 = s.regs.r9 ∧ after.regs.r8 = s.regs.r8 := by
  subst after
  simp [linearState, chooseIndex, executeAt, sites, step, Cpu.stopped, live, wellFormed2,
    Operand.isMem, Cpu.writeOperand, Cpu.setReg, Cpu.setRip, Cpu.setFlags, Cpu.undefBit, Regs.set,
    Flags.shiftCount, memArg]

private theorem lookup_seed (s : Cpu) (live : s.ms = none) :
    (executeAt 11 s).regs.rax = s.regs.rax := by
  simp [executeAt, sites, step, Cpu.stopped, live, wellFormed2, Operand.isMem,
    Cpu.writeOperand, Cpu.setReg, Cpu.setRip, Regs.set]

set_option maxHeartbeats 1000000 in
theorem iteration {base : Val} {s : Cpu}
    (loaded : ImageLoaded base s.mem) (live : s.ms = none) (pc : s.rip = base + 27#64)
    (table : s.regs.r9 = base + BitVec.ofNat 64 tableOffset)
    (target : canonical (base + 22#64) = true) : Iteration base s := by
  have block := linear_steps (s := s) (index := 7) (n := 7) loaded live pc (by decide)
    (fun i lo hi => by
      obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl :
          i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 := by omega
      all_goals decide)
  let before := linearState 7 7 s
  have bk : before.rip = base + 50#64 := block.pc
  have jumped := jump_back bk block.live target
  have fetched := retireAt (s := before) ⟨14, by decide⟩ (block.mem.symm ▸ loaded) bk
  let indexed := chooseIndex s
  have liveIndex : indexed.ms = none := by
    simp [indexed, chooseIndex, executeAt, sites, step, Cpu.stopped, live, wellFormed2, Operand.isMem,
      Cpu.writeOperand, Cpu.setReg, Cpu.setRip, Cpu.setFlags, Cpu.undefBit, memArg]
  have memoryIndex : indexed.mem = s.mem := by
    simp [indexed, chooseIndex, executeAt, sites, step, Cpu.stopped, live, wellFormed2, Operand.isMem,
      Cpu.writeOperand, Cpu.setReg, Cpu.setRip, Cpu.setFlags, Cpu.undefBit, memArg]
  have index : indexed.regs.rcx = BitVec.ofNat 64 (tableIndex s).val := by
    rw [choose_index s live]
    let idx := indexWord s
    change idx.setWidth 64 = BitVec.ofNat 64 idx.toNat
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth_of_le (by decide : 8 ≤ 64), BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (Nat.lt_trans idx.isLt (by decide))]
  let looked := executeAt 11 indexed
  have loadedWord := lookup_table (s := indexed) (tableIndex s) liveIndex (memoryIndex.symm ▸ loaded)
    ((indexed_table s live).trans table) index
  have lookupLive : looked.ms = none := by
    simp [looked, executeAt, sites, step, Cpu.stopped, liveIndex, wellFormed2, Operand.isMem,
      Cpu.writeOperand, Cpu.setReg, Cpu.setRip]
  have result := update_word looked lookupLive
  have seed : looked.regs.rax = s.regs.rax :=
    (lookup_seed indexed liveIndex).trans (indexed_seed s live)
  have crc : before.regs.rax =
      (linkedTableStep (s.regs.rax.setWidth 32) (payloadByte s)).setWidth 64 := by
    change (executeAt 13 (executeAt 12 looked)).regs.rax = _
    rw [result, seed, loadedWord]
    simp only [linkedTableStep, tableIndex, indexWord, BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64),
      BitVec.setWidth_eq]
  have fields := final_body_fields (s := s) (after := before) rfl live
  have path := block.path.join (Prefix.next (by decide) fetched (.refl _))
  constructor
  · exact path
  · change (executeAt 14 before).rip = _
    rw [jumped]
  · change (executeAt 14 before).ms = _
    rw [jumped]
    exact block.live
  · change (executeAt 14 before).mem = _
    rw [jumped]
    exact block.mem
  · change (executeAt 14 before).regs.rsp = _
    rw [jumped]
    exact block.stack
  · change callerView (executeAt 14 before) = _
    rw [jumped]
    exact block.frame
  · change (executeAt 14 before).oracle.bits = _
    rw [jumped]
    exact block.oracleBits
  · change (executeAt 14 before).oracle.cursor = _
    rw [jumped]
    exact block.oracleCount
  · change (executeAt 14 before).regs.rdx = _
    rw [jumped]
    exact fields.1.trans (choose_cursor s live)
  · change (executeAt 14 before).regs.r9 = _
    rw [jumped]
    exact fields.2.1
  · change (executeAt 14 before).regs.r8 = _
    rw [jumped]
    exact fields.2.2
  · change (executeAt 14 before).regs.rax = _
    rw [jumped]
    exact crc

def byteIndex (word : Word) (byte : UInt8) : BitVec 8 :=
  (word ^^^ byte.toBitVec.setWidth 32).setWidth 8

def bodyEvents (base stack cursor : Val) (index : BitVec 8) : List Event :=
  [siteEvent base stack 27 3 [⟨cursor, 1⟩], siteEvent base stack 30 3,
    siteEvent base stack 33 2, siteEvent base stack 35 6,
    siteEvent base stack 41 4 [⟨base + BitVec.ofNat 64 tableOffset +
      index.setWidth 64 * 4#64, 4⟩],
    siteEvent base stack 45 3, siteEvent base stack 48 2, siteEvent base stack 50 2]

set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 1000000 in
theorem body_trace {base : Val} {s : Cpu}
    (loaded : ImageLoaded base s.mem) (live : s.ms = none) (pc : s.rip = base + 27#64)
    (table : s.regs.r9 = base + BitVec.ofNat 64 tableOffset) :
    bodyTrace s = bodyEvents base s.regs.rsp s.regs.rdx (byteIndex (s.regs.rax.setWidth 32) (payloadByte s)) := by
  have phase (n : Nat) (fits : n ≤ 7) : LinearResult base 7 n s :=
    linear_steps loaded live pc (by change 7 + n < 21; omega)
      (fun i lo hi => by
        obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl :
            i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 := by omega
        all_goals decide)
  have a := phase 1 (by decide)
  have b := phase 2 (by decide)
  have c := phase 3 (by decide)
  have d := phase 4 (by decide)
  have e := phase 5 (by decide)
  have f := phase 6 (by decide)
  have g := phase 7 (by decide)
  have tableBase : (linearState 7 4 s).regs.r9 = base + BitVec.ofNat 64 tableOffset :=
    (indexed_table s live).trans table
  have tableOffsetReg : (linearState 7 4 s).regs.rcx =
      (byteIndex (s.regs.rax.setWidth 32) (payloadByte s)).setWidth 64 := choose_index s live
  change [observed s sites[7]!, observed (linearState 7 1 s) sites[8]!,
    observed (linearState 7 2 s) sites[9]!, observed (linearState 7 3 s) sites[10]!,
    observed (linearState 7 4 s) sites[11]!, observed (linearState 7 5 s) sites[12]!,
    observed (linearState 7 6 s) sites[13]!, observed (linearState 7 7 s) sites[14]!] = _
  simp [bodyEvents, siteEvent, observed, sites, pc, a.pc, b.pc, c.pc, d.pc, e.pc, f.pc, g.pc,
    a.stack, b.stack, c.stack, d.stack, e.stack, f.stack, g.stack, tableBase, tableOffsetReg,
    Ea.addr, Ea.offset, memArg, Regs.get, Scale.toVal, Size.bytes]

end Snappy.Crc32c.X86_64

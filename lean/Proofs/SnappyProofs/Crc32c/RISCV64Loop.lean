import SnappyProofs.Crc32c.RISCV64Iteration

noncomputable section

namespace Snappy.Crc32c.RISCV64

open LeanRV64D LeanRV64D.Functions
open SnappyProofs.RISCV64Scalar
open SnappyProofs.Crc32c (linkedTableStep)

def Payload (memory : Memory) (start : Addr) : List UInt8 → Prop
  | [] => True
  | byte :: rest => memory.read8 start = byte.toBitVec ∧ Payload memory (start + 1#64) rest

def loopSites : Nat → List Site
  | 0 => [slot ⟨8, by decide⟩]
  | n + 1 => [slot ⟨8, by decide⟩] ++ bodySites ++ loopSites n

theorem loop_sites_length (n : Nat) : (loopSites n).length = 11*n + 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [loopSites, List.length_append, List.length_cons, List.length_nil, ih]
    change 1 + 10 + (11*n + 1) = 11*(n+1) + 1
    omega

def guardEvents (base : Addr) : List Event := [siteEvent base (slot ⟨8, by decide⟩)]

def loopEvents (base cursor : Addr) (word : Word) : List UInt8 → List Event
  | [] => guardEvents base
  | byte :: rest =>
    let index := byteIndex word byte
    guardEvents base ++ (bodyEvents base cursor ⟨index.toNat, index.isLt⟩ ++
      loopEvents base (cursor + 1#64) (linkedTableStep word byte) rest)

structure LoopInput (entry m : RegisterMachine) (memory : Memory) (initial s : CPU)
    (offset : Nat) (bytes : List UInt8) : Prop where
  regs : RegistersAgree m s
  same : SystemRegistersAgree entry m
  ram : RAMAgrees memory m
  pc : s.pc = initial.pc + 22#64
  range : offset + bytes.length = (payloadCount memory initial).toNat
  cursor : s.reg 12 = payloadStart memory initial + BitVec.ofNat 64 offset
  finish : (s.reg 13).toNat = (s.reg 12).toNat + bytes.length
  table : s.reg 14 = tableStart initial
  read : Payload memory (s.reg 12) bytes
  crc : ((s.reg 15).setWidth 32).setWidth 64 = s.reg 15

structure LoopResult (entry m after : RegisterMachine) (memory : Memory) (initial s final : CPU)
    (bytes : List UInt8) : Prop where
  path : FetchedRun initial.pc m (loopSites bytes.length) after
  regs : RegistersAgree after final
  same : SystemRegistersAgree entry after
  ram : RAMAgrees memory after
  mem : after.mem = m.mem
  pc : final.pc = initial.pc + 56#64
  crc : final.reg 15 = (bytes.foldl linkedTableStep ((s.reg 15).setWidth 32)).setWidth 64
  trace : events initial.pc m (loopSites bytes.length) = loopEvents initial.pc (s.reg 12) ((s.reg 15).setWidth 32) bytes
  keeps : ∀ r : Reg, r ≠ 5 → r ≠ 12 → r ≠ 15 → final.reg r = s.reg r

set_option maxHeartbeats 4000000 in
theorem fetched_loop {entry m : RegisterMachine} {memory : Memory} {initial s : CPU}
    (code : CallCode entry memory initial.pc) (profile : DecodeProfile entry)
    (bare : BareMachine entry) (policy : DataPolicy entry memory initial)
    {offset : Nat} {bytes : List UInt8} (input : LoopInput entry m memory initial s offset bytes) :
    ∃ after final, LoopResult entry m after memory initial s final bytes := by
  have target : Sail.BitVec.access (initial.pc + 56#64) 0 = 0#1 :=
    code.aligned (slot ⟨19, by decide⟩) (slot_mem _)
  induction bytes generalizing m s offset with
  | nil =>
    obtain ⟨last, guard, regs, mem, same⟩ := fetch_guard code profile bare input.regs input.same input.ram
      input.pc target
    have arrived : (guardView s).pc = initial.pc + 56#64 := by
      rw [guard_result, input.finish, List.length_nil, Nat.add_zero, ite_eq_left (Nat.le_refl _),
        input.pc, BitVec.add_assoc]
      rfl
    refine ⟨last, guardView s, guard, regs, input.same.trans same, ram_after input.ram mem, mem,
      arrived, input.crc.symm, ?_, fun _ _ _ _ => rfl⟩
    change events initial.pc m [slot ⟨8, by decide⟩] = guardEvents initial.pc
    rw [events_registerOnly guard (registerOnly_all (by decide +kernel))]
    rfl
  | cons byte rest ih =>
    obtain ⟨entered, guard, regs, mem, same⟩ := fetch_guard code profile bare input.regs input.same input.ram
      input.pc target
    let body := guardView s
    have fallthrough : body.pc = initial.pc + 26#64 := by
      change (guardView s).pc = _
      have within : ¬(s.reg 13).toNat ≤ (s.reg 12).toNat := by
        rw [input.finish, List.length_cons]
        omega
      rw [guard_result, ite_eq_right within, input.pc, BitVec.add_assoc]
      rfl
    have room : offset < (payloadCount memory initial).toNat := by
      rw [← input.range, List.length_cons]
      omega
    have bodyTable : body.reg 14 = tableStart initial := input.table
    have bodyCursor : body.reg 12 = payloadStart memory initial + BitVec.ofNat 64 offset := input.cursor
    obtain ⟨next, processed, afterRegs, afterMem, afterSame, bodyTrace⟩ := fetched_body (s := body) code profile bare
      policy regs (input.same.trans same) (ram_after input.ram mem) fallthrough bodyTable offset room bodyCursor
    let updated := bodyView memory body
    have cursor : updated.reg 12 = s.reg 12 + 1#64 := body_cursor memory body
    have nextCursor : updated.reg 12 =
        payloadStart memory initial + BitVec.ofNat 64 (offset + 1) := by
      rw [cursor, input.cursor, BitVec.add_assoc, BitVec.ofNat_add_ofNat]
    have nextEnd : updated.reg 13 = s.reg 13 :=
      body_keeps memory body 13 (by decide) (by decide) (by decide)
    have bound : (updated.reg 13).toNat = (updated.reg 12).toNat + rest.length := by
      have max := (s.reg 13).isLt
      rw [input.finish, List.length_cons] at max
      rw [nextEnd, cursor, BitVec.toNat_add]
      change (s.reg 13).toNat = ((s.reg 12).toNat + 1) % 2^64 + rest.length
      rw [Nat.mod_eq_of_lt (by omega), input.finish, List.length_cons]
      omega
    have nextTable : updated.reg 14 = tableStart initial :=
      (body_keeps memory body 14 (by decide) (by decide) (by decide)).trans input.table
    have nextRead : Payload memory (updated.reg 12) rest := by
      rw [cursor]
      exact input.read.2
    have readByte : byteValue memory body = byte := by
      change UInt8.ofBitVec (memory.read8 (s.reg 12)) = byte
      rw [input.read.1, UInt8.ofBitVec_toBitVec]
    have crcResult : updated.reg 15 = (linkedTableStep ((s.reg 15).setWidth 32) byte).setWidth 64 := by
      rw [body_crc memory initial body bodyTable policy.tableImage input.crc, readByte]
      rfl
    have narrow : (updated.reg 15).setWidth 32 = linkedTableStep ((s.reg 15).setWidth 32) byte := by
      rw [crcResult]
      simp
    have nextNormalized : ((updated.reg 15).setWidth 32).setWidth 64 = updated.reg 15 :=
      (congrArg (fun x : BitVec 32 => x.setWidth 64) narrow).trans crcResult.symm
    have nextRange : offset + 1 + rest.length = (payloadCount memory initial).toNat := by
      rw [← input.range, List.length_cons]
      omega
    have nextInput : LoopInput entry next memory initial updated (offset + 1) rest :=
      ⟨afterRegs, input.same.trans (same.trans afterSame), ram_after input.ram (afterMem.trans mem),
        body_pc memory fallthrough, nextRange, nextCursor, bound, nextTable, nextRead, nextNormalized⟩
    obtain ⟨last, final, result⟩ := ih nextInput
    refine ⟨last, final, ?_, result.regs, result.same, result.ram,
      result.mem.trans (afterMem.trans mem), result.pc, ?_, ?_, ?_⟩
    · unfold loopSites
      exact (guard.append processed).append result.path
    · rw [result.crc, narrow]
      rfl
    · change events initial.pc m ([slot ⟨8, by decide⟩] ++ bodySites ++ loopSites rest.length) = _
      rw [events_append (guard.append processed), events_append guard, bodyTrace, result.trace,
        events_registerOnly guard (registerOnly_all (by decide +kernel)), narrow, cursor]
      simp only [loopEvents, guardEvents, indexFor, readByte, List.append_assoc]
      rfl
    · intro r x y z
      exact (result.keeps r x y z).trans (body_keeps memory body r x y z)

end Snappy.Crc32c.RISCV64

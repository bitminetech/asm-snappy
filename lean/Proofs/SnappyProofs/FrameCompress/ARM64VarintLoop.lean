import SnappyProofs.FrameCompress.ARM64Varint
import SnappyProofs.FrameCompress.ARM64Stores

namespace Snappy.FrameCompress.ARM64

open Arm64 SnappyProofs.ARM64Memory
open EthLib.Networking.Encoding.Varint

def writePreambleBytes (memory : Memory) (address : Addr) : List UInt8 → Memory
  | [] => memory
  | b :: rest => writePreambleBytes (memory.write8 address b.toBitVec) (address + 1#64) rest

private theorem singleByte (memory : Memory) (address value : Addr) :
    memory.writeSized .B8 address value = memory.write8 address (UInt8.ofNat value.toNat).toBitVec := rfl

private theorem zeroThenSmall (count fuel : Nat) (valid : count < 128 ^ (fuel + 1)) :
    count / 128 < 128 ^ fuel := by
  rw [Nat.pow_succ] at valid
  exact (Nat.div_lt_iff_lt_mul (by decide : 0 < 128)).mpr valid

private theorem strictWrite
    {base : Addr} {s : State} {fuel : Nat} (loaded : Loaded base s.mem)
    (separate : ∀ (site : Fin Image.arm64Words.length) lane, lane < 4 → ∀ i < fuel,
      base + BitVec.ofNat 64 (4 * site.val) + BitVec.ofNat 64 lane ≠
        s.readReg64 .x11 + BitVec.ofNat 64 i)
    (nonzero : 0 < fuel) (value : Addr) :
    Loaded base (s.mem.writeSized .B8 (s.readReg64 .x11) value) := by
  refine loaded.writeSized .B8 _ _ ?_
  intro site lane inWord i inside
  change i < 1 at inside
  exact separate site lane inWord i (by omega)

structure VarintDone (fuel : Nat) (before after : State) (base : Addr) : Prop where
  pc : after.pc = base + 232#64
  output : after.readReg64 .x11 = before.readReg64 .x11 +
    BitVec.ofNat 64 (encodeAux (before.readReg64 .x12).toNat fuel).length
  mem : after.mem = writePreambleBytes before.mem (before.readReg64 .x11)
    (encodeAux (before.readReg64 .x12).toNat fuel)
  sp : after.sp = before.sp
  live : after.status = before.status
  image : Loaded base after.mem
  registers : ∀ i : BitVec 5, i ≠ 11#5 → i ≠ 12#5 → i ≠ 13#5 →
    after.readReg64 (.gpr i) = before.readReg64 (.gpr i)

theorem replay_varint_loop_observed {base : Addr} {s : State} (fuel : Nat)
    (enough : (s.readReg64 .x12).toNat < 128 ^ fuel)
    (positive : 0 < fuel) (loaded : Loaded base s.mem)
    (running : s.status = .Running) (pc : s.pc = base + 204#64)
    (writable : s.mem.canWrite (s.readReg64 .x11) fuel = true)
    (separate : ∀ (site : Fin Image.arm64Words.length) lane, lane < 4 → ∀ i < fuel,
      base + BitVec.ofNat 64 (4 * site.val) + BitVec.ofNat 64 lane ≠
        s.readReg64 .x11 + BitVec.ofNat 64 i) :
    ∃ finish steps, LocalPath base steps
      (Schedule.varint base (s.readReg64 .x11) (s.readReg64 .x12).toNat fuel) s finish ∧ steps ≤ 6 * fuel ∧ VarintDone fuel s finish base := by
  induction fuel generalizing s with
  | zero => omega
  | succ fuel ih =>
    obtain ⟨checked, decision, checkPC, checkMem, checkRegs, checkStack, checkLive⟩ :=
      replay_varint_decision_observed loaded running pc
    let value := s.readReg64 .x12
    have checkedCount : checked.readReg64 .x12 = value := by
      change checked.regs.read 12#5 = s.regs.read 12#5
      rw [checkRegs]
    have checkedCursor : checked.readReg64 .x11 = s.readReg64 .x11 := by
      change checked.regs.read 11#5 = s.regs.read 11#5
      rw [checkRegs]
    have stepWrite : checked.mem.canWrite (checked.readReg64 .x11) 1 = true := by
      rw [checkMem, checkedCursor]
      simpa using canWrite_slice writable 0 1 (by omega)
    have checkedImage : Loaded base checked.mem := checkMem ▸ loaded
    have checkedLive := checkLive.trans running
    have writableCode (word : Addr) : Loaded base (checked.mem.writeSized .B8 (checked.readReg64 .x11) word) := by
      rw [checkMem, checkedCursor]
      exact strictWrite loaded separate positive word
    by_cases short : value.toNat < 128
    · have pcLast : checked.pc = base + 228#64 := by simpa only [show (s.readReg64 .x12).toNat < 128 from short, ite_true] using checkPC
      obtain ⟨finish, last, outPC, cursor, memory, stack, live, regs⟩ :=
        replay_varint_last_observed checkedImage checkedLive pcLast stepWrite
      have encoder : encodeAux value.toNat (fuel + 1) = [UInt8.ofNat value.toNat] := by
        simp [encodeAux, groupSize, payloadBits, short]
      have endMem : finish.mem = writePreambleBytes s.mem (s.readReg64 .x11)
          (encodeAux value.toNat (fuel + 1)) := by
        rw [memory, checkMem, checkedCursor, checkedCount, encoder, writePreambleBytes, singleByte]
        rfl
      have kept : Loaded base finish.mem := memory ▸ writableCode (checked.readReg64 .x12)
      refine ⟨finish, 3, ?_, by omega,
        ⟨outPC, by rw [cursor, checkedCursor, encoder]; rfl, endMem, stack.trans checkStack,
          live.trans checkLive, kept, ?_⟩⟩
      · rw [checkedCursor] at last
        simpa only [Schedule.varint, show (s.readReg64 .x12).toNat < 128 from short, ite_true] using
          decision.append last
      · intro i cursorReg _ _
        rw [regs _ cursorReg]
        simp [State.readReg64, checkRegs]
    · have pcMore : checked.pc = base + 212#64 := by simpa only [show ¬(s.readReg64 .x12).toNat < 128 from short, ite_false] using checkPC
      obtain ⟨next, more, nextPC, cursor, nextCount, memory, stack, live, regs⟩ :=
        replay_varint_more_observed checkedImage checkedLive pcMore stepWrite (writableCode (checked.readReg64 .x12 ||| 128#64))
      have divide : (next.readReg64 .x12).toNat = value.toNat / 128 := by
        rw [nextCount, checkedCount, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
      have canContinue : (next.readReg64 .x12).toNat < 128 ^ fuel := by
        rw [divide]
        exact zeroThenSmall _ _ enough
      have moreFuel : 0 < fuel := by
        cases fuel with
        | zero =>
          change value.toNat < 128 at enough
          omega
        | succ fuel => omega
      have atNext : next.readReg64 .x11 = s.readReg64 .x11 + 1#64 := cursor.trans (congrArg (· + 1#64) checkedCursor)
      have grantNext : next.mem.canWrite (next.readReg64 .x11) fuel = true := by
        rw [memory, atNext, checkMem]
        unfold Memory.canWrite
        rw [allPerm_eq (fun a => sized_permissions s.mem .B8 _ _ a)]
        exact canWrite_slice writable 1 fuel (by omega)
      have codeNext : Loaded base next.mem := memory ▸ writableCode (checked.readReg64 .x12 ||| 128#64)
      have sepNext : ∀ (site : Fin Image.arm64Words.length) lane, lane < 4 → ∀ i < fuel,
          base + BitVec.ofNat 64 (4 * site.val) + BitVec.ofNat 64 lane ≠
            next.readReg64 .x11 + BitVec.ofNat 64 i := by
        intro site lane inside i offset
        rw [atNext, BitVec.add_assoc (s.readReg64 .x11)]
        change _ ≠ s.readReg64 .x11 + (BitVec.ofNat 64 1 + BitVec.ofNat 64 i)
        rw [← BitVec.ofNat_add]
        exact separate site lane inside (1 + i) (by omega)
      obtain ⟨finish, suffixSteps, suffix, bound, result⟩ :=
        ih canContinue moreFuel codeNext (live.trans checkedLive) nextPC grantNext sepNext
      have encoder : encodeAux value.toNat (fuel + 1) =
          varintGroup value :: encodeAux (value.toNat / 128) fuel := by
        simp [encodeAux, groupSize, payloadBits, continuation, short, varintGroup_natural]
      refine ⟨finish, 6 + suffixSteps, ?_, by omega,
        ⟨result.pc, ?_, ?_, result.sp.trans (stack.trans checkStack), result.live.trans (live.trans checkLive), result.image, ?_⟩⟩
      · rw [atNext, divide] at suffix
        rw [checkedCursor] at more
        simpa only [Schedule.varint, show ¬(s.readReg64 .x12).toNat < 128 from short, ite_false, ← Nat.add_assoc, value] using
          decision.append (more.append suffix)
      · rw [result.output, divide, atNext, encoder, List.length_cons,
          BitVec.ofNat_add, BitVec.add_assoc, BitVec.add_comm (1#64)]
      · rw [result.mem, divide, atNext, memory, checkMem, checkedCursor, checkedCount, encoder, writePreambleBytes]
        rw [singleByte]
        have group : varintGroup value = UInt8.ofNat (value ||| 128#64).toNat := by simp [varintGroup, short]
        rw [group]
      · intro i cursorReg countReg tagReg
        rw [result.registers _ cursorReg countReg tagReg, regs _ cursorReg countReg tagReg]
        simp [State.readReg64, checkRegs]

theorem replay_varint_loop {base : Addr} {s : State} (fuel : Nat)
    (enough : (s.readReg64 .x12).toNat < 128 ^ fuel)
    (positive : 0 < fuel) (loaded : Loaded base s.mem)
    (running : s.status = .Running) (pc : s.pc = base + 204#64)
    (writable : s.mem.canWrite (s.readReg64 .x11) fuel = true)
    (separate : ∀ (site : Fin Image.arm64Words.length) lane, lane < 4 → ∀ i < fuel,
      base + BitVec.ofNat 64 (4 * site.val) + BitVec.ofNat 64 lane ≠
        s.readReg64 .x11 + BitVec.ofNat 64 i) :
    ∃ finish steps trace, LocalPath base steps trace s finish ∧ steps ≤ 6 * fuel ∧ VarintDone fuel s finish base := by
  obtain ⟨finish, steps, path, limit, facts⟩ :=
    replay_varint_loop_observed fuel enough positive loaded running pc writable separate
  exact ⟨finish, steps, _, path, limit, facts⟩

end Snappy.FrameCompress.ARM64

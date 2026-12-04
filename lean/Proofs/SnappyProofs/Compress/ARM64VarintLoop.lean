import SnappyProofs.Compress.ARM64Varint
import EthLib.Networking.Proofs.Encoding.Varint

namespace Snappy.Compress.ARM64

open Arm64 SnappyProofs.ARM64Memory
open EthLib.Networking.Encoding.Varint

theorem allPerm_slice {m : Memory} {test : Option Perm → Bool} {base : Addr}
    {size : Nat} (granted : m.allPerm test base size = true) (offset width : Nat)
    (inside : offset + width ≤ size) :
    m.allPerm test (base + BitVec.ofNat 64 offset) width = true := by
  induction size generalizing base offset width with
  | zero =>
    obtain rfl : width = 0 := by omega
    rfl
  | succ size ih =>
    have both : test (m.perm base) = true ∧ m.allPerm test (base + 1#64) size = true := by
      simpa only [Memory.allPerm, Bool.and_eq_true] using granted
    cases offset with
    | zero =>
      rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
      cases width with
      | zero => rfl
      | succ width =>
        simp only [Memory.allPerm, Bool.and_eq_true, both.1, true_and]
        simpa using ih both.2 0 width (by omega)
    | succ offset =>
      have suffix := ih both.2 offset width (by omega)
      simpa only [BitVec.ofNat_add, Nat.succ_eq_add_one, BitVec.add_assoc, BitVec.add_comm (1#64)] using suffix

theorem canWrite_slice {m : Memory} {base : Addr} {size : Nat}
    (granted : m.canWrite base size = true) (offset width : Nat) (inside : offset + width ≤ size) :
    m.canWrite (base + BitVec.ofNat 64 offset) width = true :=
  allPerm_slice granted offset width inside

theorem sized_permissions (memory : Memory) (width : MemWidth) (dest value address : Addr) :
    (memory.writeSized width dest value).perm address = memory.perm address := by
  cases width <;> simp only [Memory.writeSized, Memory.write16, Memory.write32, write8_perm, write64_perm]

private theorem outside8 (memory : Memory) (dest address : Addr) (value : BitVec 8) (apart : address ≠ dest) :
    (memory.write8 dest value).cells address = memory.cells address := by
  simp [Memory.write8, apart]

theorem sized_outside (memory : Memory) (width : MemWidth) (dest value address : Addr)
    (apart : ∀ i < width.bytes, address ≠ dest + BitVec.ofNat 64 i) :
    (memory.writeSized width dest value).cells address = memory.cells address := by
  cases width
  · have at0 : address ≠ dest := by simpa using apart 0 (by decide)
    exact outside8 _ _ _ _ at0
  · simp only [Memory.writeSized, Memory.write16]
    rw [outside8 _ _ _ _ (apart 1 (by decide)), outside8 _ _ _ _ (apart 0 (by decide))]
  · simp only [Memory.writeSized, Memory.write32]
    rw [outside8 _ _ _ _ (apart 3 (by decide)), outside8 _ _ _ _ (apart 2 (by decide)),
      outside8 _ _ _ _ (apart 1 (by decide)), outside8 _ _ _ _ (apart 0 (by decide))]
  · exact write64_cells_outside _ _ _ _ apart

theorem Loaded.writeSized {base : Addr} {memory : Memory} (loaded : Loaded base memory)
    (width : MemWidth) (dest value : Addr)
    (apart : ∀ (site : Fin Image.arm64Words.length) lane, lane < 4 →
      ∀ i < width.bytes, base + BitVec.ofNat 64 (4 * site.val) + BitVec.ofNat 64 lane ≠
      dest + BitVec.ofNat 64 i) :
    Loaded base (memory.writeSized width dest value) :=
  loaded_of_cells loaded (fun loc => sized_permissions memory width dest value loc)
    (fun site lane within => sized_outside memory width dest value _ (apart site lane within))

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
  pc : after.pc = base + 148#64
  output : after.readReg64 .x11 = before.readReg64 .x11 +
    BitVec.ofNat 64 (encodeAux (before.readReg64 .x12).toNat fuel).length
  mem : after.mem = writePreambleBytes before.mem (before.readReg64 .x11)
    (encodeAux (before.readReg64 .x12).toNat fuel)
  sp : after.sp = before.sp
  live : after.status = before.status
  image : Loaded base after.mem
  registers : ∀ i : BitVec 5, i ≠ 11#5 → i ≠ 12#5 → i ≠ 13#5 →
    after.readReg64 (.gpr i) = before.readReg64 (.gpr i)

theorem replay_varint_loop {base : Addr} {s : State} (fuel : Nat)
    (enough : (s.readReg64 .x12).toNat < 128 ^ fuel)
    (positive : 0 < fuel) (loaded : Loaded base s.mem)
    (running : s.status = .Running) (pc : s.pc = base + 120#64)
    (writable : s.mem.canWrite (s.readReg64 .x11) fuel = true)
    (separate : ∀ (site : Fin Image.arm64Words.length) lane, lane < 4 → ∀ i < fuel,
      base + BitVec.ofNat 64 (4 * site.val) + BitVec.ofNat 64 lane ≠
        s.readReg64 .x11 + BitVec.ofNat 64 i) :
    ∃ finish steps trace, WrapperSteps base steps trace s finish ∧ steps ≤ 6 * fuel ∧ VarintDone fuel s finish base ∧
      trace = varintSchedule base (s.readReg64 .x11) (encodeAux (s.readReg64 .x12).toNat fuel) := by
  induction fuel generalizing s with
  | zero => omega
  | succ fuel ih =>
    obtain ⟨checked, _, decision, checkPC, checkMem, checkRegs, checkStack, checkLive, decisionTrace⟩ :=
      replay_varint_decision loaded running pc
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
    · have pcLast : checked.pc = base + 144#64 := by simpa only [show (s.readReg64 .x12).toNat < 128 from short, ite_true] using checkPC
      obtain ⟨finish, _, last, outPC, cursor, memory, stack, live, regs, lastTrace⟩ :=
        replay_varint_last checkedImage checkedLive pcLast stepWrite
      have encoder : encodeAux value.toNat (fuel + 1) = [UInt8.ofNat value.toNat] := by
        simp [encodeAux, groupSize, payloadBits, short]
      have endMem : finish.mem = writePreambleBytes s.mem (s.readReg64 .x11)
          (encodeAux value.toNat (fuel + 1)) := by
        rw [memory, checkMem, checkedCursor, checkedCount, encoder, writePreambleBytes, singleByte]
        rfl
      have kept : Loaded base finish.mem := memory ▸ writableCode (checked.readReg64 .x12)
      refine ⟨finish, 3, _, decision.append last, by omega,
        ⟨outPC, by rw [cursor, checkedCursor, encoder]; rfl, endMem, stack.trans checkStack,
          live.trans checkLive, kept, ?_⟩, ?_⟩
      · intro i cursorReg _ _
        rw [regs _ cursorReg]
        simp [State.readReg64, checkRegs]
      · rw [decisionTrace, lastTrace, checkedCursor, encoder]
        rfl
    · have pcMore : checked.pc = base + 128#64 := by simpa only [show ¬(s.readReg64 .x12).toNat < 128 from short, ite_false] using checkPC
      obtain ⟨next, _, more, nextPC, cursor, nextCount, memory, stack, live, regs, moreTrace⟩ :=
        replay_varint_more checkedImage checkedLive pcMore stepWrite (writableCode (checked.readReg64 .x12 ||| 128#64))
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
      obtain ⟨finish, _, _, suffix, bound, result, suffixTrace⟩ :=
        ih canContinue moreFuel codeNext (live.trans checkedLive) nextPC grantNext sepNext
      have encoder : encodeAux value.toNat (fuel + 1) =
          varintGroup value :: encodeAux (value.toNat / 128) fuel := by
        simp [encodeAux, groupSize, payloadBits, continuation, short, varintGroup_natural]
      refine ⟨finish, _, _, (decision.append more).append suffix, by omega,
        ⟨result.pc, ?_, ?_, result.sp.trans (stack.trans checkStack), result.live.trans (live.trans checkLive), result.image, ?_⟩, ?_⟩
      · rw [result.output, divide, atNext, encoder, List.length_cons,
          BitVec.ofNat_add, BitVec.add_assoc, BitVec.add_comm (1#64)]
      · rw [result.mem, divide, atNext, memory, checkMem, checkedCursor, checkedCount, encoder, writePreambleBytes]
        rw [singleByte]
        have group : varintGroup value = UInt8.ofNat (value ||| 128#64).toNat := by simp [varintGroup, short]
        rw [group]
      · intro i cursorReg countReg tagReg
        rw [result.registers _ cursorReg countReg tagReg, regs _ cursorReg countReg tagReg]
        simp [State.readReg64, checkRegs]
      · rw [decisionTrace, moreTrace, suffixTrace, checkedCursor, atNext, divide, encoder]
        have longer := EthLib.Networking.Proofs.Encoding.Varint.encodeAux_ne_nil
          (n := value.toNat / 128) moreFuel
        cases rest : encodeAux (value.toNat / 128) fuel with
        | nil => exact (longer rest).elim
        | cons tag suffix => rfl

end Snappy.Compress.ARM64

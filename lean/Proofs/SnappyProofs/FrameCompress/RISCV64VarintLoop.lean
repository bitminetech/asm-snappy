import SnappyProofs.FrameCompress.RISCV64VarintStep

noncomputable section

set_option maxHeartbeats 5000000
set_option maxRecDepth 8000

namespace Snappy.FrameCompress.RISCV64

open SnappyProofs.RISCV64Scalar
open Snappy.Compress.RISCV64
open Snappy.ReadLength.RISCV64 (Event)
open EthLib.Networking.Encoding.Varint

def varintGroup (remaining : Addr) : UInt8 :=
  UInt8.ofNat (if remaining.toNat < 128 then remaining else remaining ||| 128#64).toNat

theorem varintGroup_natural (remaining : Addr) :
    varintGroup remaining = UInt8.ofNat
      (if remaining.toNat < 128 then remaining.toNat else remaining.toNat % 128 + 128) := by
  by_cases last : remaining.toNat < 128
  · simp [varintGroup, last]
  · simp only [varintGroup, last, ite_false]
    have digit : BitVec.ofNat 8 (remaining.toNat % 128 + 128) =
        (remaining.setWidth 7).zeroExtend 8 + 128#8 := by
      apply BitVec.eq_of_toNat_eq
      simp [BitVec.toNat_setWidth]
    have taken : (remaining ||| 128#64).setWidth 8 =
        (remaining.setWidth 7).zeroExtend 8 + 128#8 := by
      let digit := remaining.setWidth 7
      let hi := (remaining.setWidth 8).extractLsb' 7 1
      have split : remaining.setWidth 8 = hi ++ digit := by
        have halves := BitVec.eq_extractLsb'_append_extractLsb' (remaining.setWidth 8) 1 (by decide)
        simpa [hi, digit, ← BitVec.setWidth_eq_extractLsb' (by decide : 7 ≤ 8), BitVec.setWidth_setWidth] using halves
      have tag : (128#64).setWidth 8 = 1#1 ++ 0#7 := rfl
      rw [BitVec.setWidth_or, split, tag, BitVec.or_append, BitVec.or_zero]
      have high : hi ||| 1#1 = 1#1 := BitVec.or_allOnes
      rw [high]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_append_eq_mul_add, BitVec.toNat_add, BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth_of_le (by decide : 7 ≤ 8)]
      have fits := digit.isLt
      change 128 + digit.toNat = (digit.toNat + 128) % 256
      rw [Nat.mod_eq_of_lt (by omega), Nat.add_comm]
    apply UInt8.toBitVec_inj.mp
    change BitVec.ofNat 8 (remaining ||| 128#64).toNat = BitVec.ofNat 8 _
    rw [digit]
    exact taken

def writeVarint (memory : Memory) (address : Addr) : List UInt8 → Memory
  | [] => memory
  | byte :: rest => writeVarint (memory.write8 address byte.toBitVec) (address + 1) rest

def scheduleVarint (p : Placement) : Nat → Nat → Addr → List Event
  | 0, _, _ => []
  | fuel + 1, size, address =>
    varintTestTrace p ++
      (if size < 128 then varintLastTrace p address
       else varintMoreTrace p address ++ scheduleVarint p fuel (size / 128) (address + 1))

structure VarintDone (start : Invocation) (fuel : Nat) (before after : Cursor start) : Prop where
  pc : after.cpu.pc = start.place.code + 194
  cursor : after.cpu.reg 10#5 = before.cpu.reg 10#5 +
    BitVec.ofNat 64 (encodeAux (before.cpu.reg 5#5).toNat fuel).length
  registers : OtherVarintRegs before.cpu after.cpu
  bytes : after.memory = writeVarint before.memory (before.cpu.reg 10#5)
    (encodeAux (before.cpu.reg 5#5).toNat fuel)

theorem varintLoop {start : Invocation} {raw : Encoder.Image} (entry : Entry raw start) (fuel : Nat)
    (cur : Cursor start) (pc : cur.cpu.pc = start.place.code + 164#64)
    (enough : (cur.cpu.reg 5#5).toNat < 128 ^ fuel) (nonzero : 0 < fuel)
    (grants : ∀ i < fuel, Writable start.place (cur.cpu.reg 10#5 + BitVec.ofNat 64 i) 1) :
    ∃ finish : Cursor start,
      Path start.place.code
        (scheduleVarint start.place fuel (cur.cpu.reg 5#5).toNat (cur.cpu.reg 10#5)) cur.machine finish.machine ∧
      (scheduleVarint start.place fuel (cur.cpu.reg 5#5).toNat (cur.cpu.reg 10#5)).length ≤ 7 * fuel ∧
      VarintDone start fuel cur finish := by
  induction fuel generalizing cur with
  | zero => omega
  | succ fuel ih =>
    obtain ⟨tested, testRun, testPC, retained, unchanged⟩ := varintTest entry cur pc
    have n : tested.cpu.reg 5#5 = cur.cpu.reg 5#5 := retained 5 (by decide)
    have dst : tested.cpu.reg 10#5 = cur.cpu.reg 10#5 := retained 10 (by decide)
    change tested.cpu.pc = start.place.code + (if (cur.cpu.reg 5#5).toNat < 128 then 188#64 else 172#64) at testPC
    have grant : Writable start.place (tested.cpu.reg 10#5) 1 := by
      change Writable start.place (tested.cpu.reg 10#5) 1
      rw [dst]
      simpa using grants 0 (by omega)
    by_cases last : (cur.cpu.reg 5#5).toNat < 128
    · have label : tested.cpu.pc = start.place.code + 188#64 := by
        simpa only [last, ite_true] using testPC
      obtain ⟨finish, finalRun, finalPC, finalCursor, finalRegs, finalBytes⟩ := varintLast entry tested label grant
      have pureBytes : encodeAux (cur.cpu.reg 5#5).toNat (fuel + 1) = [UInt8.ofNat (cur.cpu.reg 5#5).toNat] := by
        simp [encodeAux, groupSize, payloadBits, last]
      have trace : scheduleVarint start.place (fuel + 1) (cur.cpu.reg 5#5).toNat (cur.cpu.reg 10#5) =
          varintTestTrace start.place ++ varintLastTrace start.place (tested.cpu.reg 10#5) := by
        simp only [scheduleVarint, last, ite_true, dst]
      refine ⟨finish, trace ▸ testRun.append finalRun, ?_, ⟨finalPC, ?_, ?_, ?_⟩⟩
      · rw [trace]
        change 4 ≤ 7 * (fuel + 1)
        omega
      · change finish.cpu.reg 10#5 = tested.cpu.reg 10#5 + 1#64 at finalCursor
        rw [finalCursor, pureBytes]
        change tested.cpu.reg 10#5 + 1#64 = cur.cpu.reg 10#5 + 1#64
        rw [dst]
      · intro r x y z
        exact (finalRegs r x y z).trans (retained r y)
      · rw [finalBytes, pureBytes, writeVarint, writeVarint, unchanged]
        change cur.memory.write8 (tested.cpu.reg 10#5) ((tested.cpu.reg 5#5).setWidth 8) =
          cur.memory.write8 (cur.cpu.reg 10#5) (UInt8.ofNat (cur.cpu.reg 5#5).toNat).toBitVec
        rw [dst, n]
        rfl
    · have label : tested.cpu.pc = start.place.code + 172#64 := by
        simpa only [last, ite_false] using testPC
      obtain ⟨next, moreRun, nextPC, nextCursor, nextCount, moreRegs, moreBytes⟩ := varintMore entry tested label grant
      have divided : (next.cpu.reg 5#5).toNat = (cur.cpu.reg 5#5).toNat / 128 := by
        change (next.cpu.reg 5#5).toNat = (cur.cpu.reg 5#5).toNat / 128
        have shifted : next.cpu.reg 5#5 = tested.cpu.reg 5#5 >>> 7 := nextCount
        rw [shifted, n, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
      have remainingFits : (next.cpu.reg 5#5).toNat < 128 ^ fuel := by
        rw [divided]
        rw [Nat.pow_succ] at enough
        exact (Nat.div_lt_iff_lt_mul (by decide : 0 < 128)).mpr enough
      have moreFuel : 0 < fuel := by
        cases fuel with
        | zero => change (cur.cpu.reg 5#5).toNat < 128 at enough; exact False.elim (last enough)
        | succ f => omega
      have address : next.cpu.reg 10#5 = cur.cpu.reg 10#5 + 1#64 := nextCursor.trans (congrArg (· + 1#64) dst)
      have nextGrants (i : Nat) (within : i < fuel) :
          Writable start.place (next.cpu.reg 10#5 + BitVec.ofNat 64 i) 1 := by
        change Writable start.place (next.cpu.reg 10#5 + BitVec.ofNat 64 i) 1
        rw [address, BitVec.add_assoc]
        change Writable start.place (cur.cpu.reg 10#5 + (BitVec.ofNat 64 1 + BitVec.ofNat 64 i)) 1
        rw [← BitVec.ofNat_add]
        exact grants (1 + i) (by omega)
      obtain ⟨finish, tail, tailBound, done⟩ := ih next nextPC remainingFits moreFuel nextGrants
      have tagged : varintGroup (cur.cpu.reg 5#5) = UInt8.ofNat ((cur.cpu.reg 5#5).toNat % 128 + 128) := by
        rw [varintGroup_natural, ite_eq_right last]
      have bytes : encodeAux (cur.cpu.reg 5#5).toNat (fuel + 1) =
          varintGroup (cur.cpu.reg 5#5) :: encodeAux ((cur.cpu.reg 5#5).toNat / 128) fuel := by
        simp [encodeAux, groupSize, payloadBits, continuation, last, tagged]
      have trace : scheduleVarint start.place (fuel + 1) (cur.cpu.reg 5#5).toNat (cur.cpu.reg 10#5) =
          varintTestTrace start.place ++ varintMoreTrace start.place (tested.cpu.reg 10#5) ++
            scheduleVarint start.place fuel (next.cpu.reg 5#5).toNat (next.cpu.reg 10#5) := by
        simp only [scheduleVarint, last, ite_false, divided, address, dst, List.append_assoc] <;> rfl
      refine ⟨finish, trace ▸ (testRun.append moreRun).append tail, ?_, ⟨done.pc, ?_, ?_, ?_⟩⟩
      · rw [trace, List.length_append, List.length_append]
        change 2 + 5 + _ ≤ _
        omega
      · rw [done.cursor, divided, bytes, List.length_cons]
        change next.cpu.reg 10#5 + _ = cur.cpu.reg 10#5 + _
        rw [address, BitVec.ofNat_add, BitVec.add_assoc, BitVec.add_comm (1#64)]
      · intro r x y z
        exact (done.registers r x y z).trans ((moreRegs r x y z).trans (retained r y))
      · rw [done.bytes, divided, bytes, writeVarint, moreBytes, unchanged]
        change writeVarint (cur.memory.write8 (tested.cpu.reg 10#5) ((tested.cpu.reg 5#5 ||| 128).setWidth 8))
          (next.cpu.reg 10#5) _ =
          writeVarint (cur.memory.write8 (cur.cpu.reg 10#5) (varintGroup (cur.cpu.reg 5#5)).toBitVec)
            (cur.cpu.reg 10#5 + 1) _
        rw [dst, n, address]
        unfold varintGroup
        rw [ite_eq_right last]
        rfl

end Snappy.FrameCompress.RISCV64

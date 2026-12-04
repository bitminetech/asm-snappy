import SnappyProofs.Crc32c.RISCV64Call

noncomputable section

namespace Snappy.Crc32c.RISCV64

open LeanRV64D LeanRV64D.Functions
open SnappyProofs.RISCV64Scalar

structure PublicEq (lm rm : Memory) (left right : CPU) : Prop where
  code : left.pc = right.pc
  descriptor : left.reg 10 = right.reg 10
  output : left.reg 11 = right.reg 11
  start : payloadStart lm left = payloadStart rm right
  count : payloadCount lm left = payloadCount rm right
  link : left.reg 1 = right.reg 1
  payload : ∀ i : Nat, i < (payloadCount lm left).toNat →
    lm.read8 (payloadStart lm left + BitVec.ofNat 64 i) =
      rm.read8 (payloadStart rm right + BitVec.ofNat 64 i)

theorem Payload.readByte {memory : Memory} {start : Addr} {bytes : List UInt8}
    (read : Payload memory start bytes) (i : Nat) (within : i < bytes.length) :
    memory.read8 (start + BitVec.ofNat 64 i) = (bytes[i]'within).toBitVec := by
  induction bytes generalizing start i with
  | nil => simp at within
  | cons byte rest ih =>
    obtain ⟨head, tail⟩ := read
    cases i with
    | zero => simpa only [BitVec.add_zero, List.getElem_cons_zero] using head
    | succ i =>
      have bound : i < rest.length := by simp only [List.length_cons] at within; omega
      have address : start + BitVec.ofNat 64 (i + 1) = (start + 1#64) + BitVec.ofNat 64 i := by
        rw [Nat.add_comm i 1, BitVec.ofNat_add, BitVec.add_assoc]
      rw [address]
      exact ih tail i bound

theorem inputs_equal {a b : RegisterMachine} {lm rm : Memory} {left right : CPU} {lb rb : ByteArray}
    (l : CallInput a lm left lb) (r : CallInput b rm right rb)
    (view : PublicEq lm rm left right) : lb = rb := by
  have length : lb.data.toList.length = rb.data.toList.length := by
    simp only [Array.length_toList]
    change lb.size = rb.size
    rw [l.extent, r.extent, view.count]
  have contents : lb.data.toList = rb.data.toList := by
    apply List.ext_getElem length
    intro i inside other
    apply UInt8.eq_iff_toBitVec_eq.mpr
    rw [← l.payload.readByte i inside, ← r.payload.readByte i other]
    apply view.payload
    rw [← l.extent]
    exact inside
  cases lb
  cases rb
  simp only [Array.toList_inj] at contents
  cases contents
  rfl

theorem schedule_equal {a b : RegisterMachine} {lm rm : Memory} {left right : CPU} {lb rb : ByteArray}
    (l : CallInput a lm left lb) (r : CallInput b rm right rb)
    (view : PublicEq lm rm left right) : schedule lm left lb = schedule rm right rb := by
  unfold schedule setupEvents suffixEvents
  rw [view.code, view.descriptor, view.output, view.start, inputs_equal l r view]

end Snappy.Crc32c.RISCV64

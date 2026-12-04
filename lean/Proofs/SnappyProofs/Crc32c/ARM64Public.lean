import SnappyProofs.Crc32c.ARM64Call

namespace Snappy.Crc32c.ARM64

open Arm64

/-- The byte-at-a-time table implementation treats the whole payload, its
span, code location, stack and output address as public. -/
structure PublicEq (left right : State) : Prop where
  code : left.pc = right.pc
  sp : left.sp = right.sp
  descriptor : ARM64.descriptor left = ARM64.descriptor right
  dest : output left = output right
  start : cursor left = cursor right
  count : ARM64.count left = ARM64.count right
  link : left.readReg64 .lr = right.readReg64 .lr
  payload : ∀ i : Nat, i < (ARM64.count left).toNat →
    left.mem.read8 (cursor left + BitVec.ofNat 64 i) =
      right.mem.read8 (cursor right + BitVec.ofNat 64 i)

theorem Payload.readByte {mem : Memory} {start : Addr} {bytes : List UInt8}
    (read : Payload mem start bytes) (i : Nat) (within : i < bytes.length) :
    mem.read8 (start + BitVec.ofNat 64 i) = (bytes[i]'within).toBitVec := by
  induction bytes generalizing start i with
  | nil => simp at within
  | cons byte rest ih =>
    obtain ⟨_, head, tail⟩ := read
    cases i with
    | zero => simpa only [BitVec.add_zero, List.getElem_cons_zero] using head
    | succ i =>
      have bound : i < rest.length := by simp only [List.length_cons] at within; omega
      have address : start + BitVec.ofNat 64 (i + 1) = (start + 1#64) + BitVec.ofNat 64 i := by
        rw [Nat.add_comm i 1, BitVec.ofNat_add, BitVec.add_assoc]
      rw [address]
      exact ih tail i bound

theorem public_inputs {left right : State} {lb rb : ByteArray}
    (lx : CallInput left lb) (rx : CallInput right rb) (view : PublicEq left right) :
    lb = rb := by
  have length : lb.data.toList.length = rb.data.toList.length := by
    simp only [Array.length_toList]
    change lb.size = rb.size
    rw [lx.extent, rx.extent, view.count]
  have contents : lb.data.toList = rb.data.toList := by
    apply List.ext_getElem length
    intro i a b
    apply UInt8.eq_iff_toBitVec_eq.mpr
    rw [← lx.payload.readByte i a, ← rx.payload.readByte i b]
    apply view.payload i
    change i < (ARM64.count left).toNat
    rw [← lx.extent]
    exact a
  cases lb
  cases rb
  simp only [Array.toList_inj] at contents
  cases contents
  rfl

theorem public_schedule {left right : State} {lb rb : ByteArray}
    (lx : CallInput left lb) (rx : CallInput right rb) (view : PublicEq left right) :
    schedule left lb = schedule right rb := by
  unfold schedule
  rw [view.code, view.sp, view.descriptor, view.start, view.dest,
    public_inputs lx rx view]

end Snappy.Crc32c.ARM64

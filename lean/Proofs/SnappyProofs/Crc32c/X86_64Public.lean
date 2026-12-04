import SnappyProofs.Crc32c.X86_64Call

namespace Snappy.Crc32c.X86_64

open X86

/-- Instruction and address observations depend on the public span bytes and
locations, the stack and return address, and the output location. -/
structure PublicEq (left right : Cpu) : Prop where
  code : left.rip = right.rip
  stack : left.regs.rsp = right.regs.rsp
  descriptor : left.regs.rdi = right.regs.rdi
  dest : left.regs.rsi = right.regs.rsi
  start : startWord left = startWord right
  count : lengthWord left = lengthWord right
  link : returnAddress left = returnAddress right
  payload : ∀ i : Nat, i < (lengthWord left).toNat →
    left.mem.read (startWord left + BitVec.ofNat 64 i) =
      right.mem.read (startWord right + BitVec.ofNat 64 i)

theorem Payload.readByte {mem : Mem} {start : Val} {bytes : List UInt8}
    (read : Payload mem start bytes) (i : Nat) (within : i < bytes.length) :
    mem.read (start + BitVec.ofNat 64 i) = (bytes[i]'within).toBitVec := by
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

theorem public_inputs {left right : Cpu} {lb rb : ByteArray}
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
    rw [← lx.extent]
    exact a
  cases lb
  cases rb
  simp only [Array.toList_inj] at contents
  cases contents
  rfl

theorem public_schedule {left right : Cpu} {lb rb : ByteArray}
    (lx : CallInput left lb) (rx : CallInput right rb) (view : PublicEq left right) :
    schedule left lb = schedule right rb := by
  unfold schedule
  rw [view.code, view.stack, view.descriptor, view.start, view.dest, public_inputs lx rx view]

end Snappy.Crc32c.X86_64

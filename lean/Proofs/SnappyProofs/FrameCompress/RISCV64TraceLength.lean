import SnappyProofs.FrameCompress.RISCV64PacketInput
import SnappyProofs.FrameCompress.RISCV64Refusal

noncomputable section

namespace Snappy.FrameCompress.RISCV64
open LeanRV64D SnappyProofs.RISCV64Scalar
open Snappy.Compress.RISCV64

@[simp] theorem linearTrace_length (base : Addr) (offset : Nat) (ops : List Operation) :
    (linearTrace base offset ops).length = ops.length := by
  induction ops generalizing offset with
  | nil => rfl
  | cons head tail ih => simp [linearTrace, ih]

theorem capacity_cost (p : Placement) : (capacityTrace p).length ≤ 31 := by
  unfold capacityTrace outputGateTrace scratchGateTrace frontTrace
  by_cases scratch : p.scratchCapacity < 109272 <;> by_cases output : p.outputCapacity < 24 <;>
    simp [scratch, output, scratchOps, limitOps] <;> omega

theorem width_cost (p : Placement) (position : Nat) : (widthTrace p position).length ≤ 4 := by
  unfold widthTrace
  split <;> first | exact (by decide : 3 ≤ 4) | exact (by decide : 4 ≤ 4)

theorem varint_cost (p : Placement) (fuel n : Nat) (dest : Addr) :
    (scheduleVarint p fuel n dest).length ≤ 8 * fuel := by
  induction fuel generalizing n dest with
  | zero => exact Nat.le_refl _
  | succ fuel ih =>
    rw [scheduleVarint]
    split
    · simp [varintTestTrace, varintLastTrace]; omega
    · have step := ih (n / 128) (dest + 1#64)
      simp [varintTestTrace, varintMoreTrace]
      omega

theorem copy_cost (p : Placement) (kind : CopyKind) (n : Nat) (src dst : Addr) :
    (copyTrace p kind src dst n).length = 1 + 7 * n := by
  induction n generalizing src dst with
  | zero => rfl
  | succ n ih =>
    simp [copyTrace, copyAdvanceOps, ih]
    omega

theorem packet_cost (p : Placement) (kind : CopyKind) (n : Nat) (src dst : Addr) :
    (packetTrace p kind src dst n).length ≤ 30 + 7 * n := by
  unfold packetTrace
  rw [List.length_append, List.length_append, copy_cost]
  cases kind <;> simp [packetAdvanceTrace, packetHeaderTrace, packetWordTrace, CopyKind.prepareHeader,
    CopyKind.prepareCopy] <;> omega

def roundBudget : Nat := 160 + 20 * 65536 + Encoder.retirementBound 65536

theorem encoder_bound_monotone {n m : Nat} (h : n ≤ m) :
    Encoder.retirementBound n ≤ Encoder.retirementBound m := by
  unfold Encoder.retirementBound
  exact Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_left 80 h) _)
    (Nat.mul_le_mul (Nat.add_le_add_left (Nat.mul_le_mul_left 100 h) _) h)

end Snappy.FrameCompress.RISCV64

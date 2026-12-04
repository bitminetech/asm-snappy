import SnappyProofs.FrameUncompress.X86_64Capacity
import SnappyProofs.FrameUncompress.X86_64ControlRows

namespace Snappy.FrameUncompress.X86_64

open X86
open Snappy.ReadLength.X86_64 (Access)

def capacityTrace (start : Invocation) : List (List Access) :=
  [fetchEvent start.place.code 40 4, fetchEvent start.place.code 44 6] ++
    if start.place.capacity < 24 then [] else
      [fetchEvent start.place.code 50 3, fetchEvent start.place.code 53 6]

structure CapacityAt (start : Invocation) (before after : Cpu) : Prop where
  pc : after.rip = start.place.code + (if start.place.capacity < 24 + start.place.length then 505#64 else 59#64)
  live : after.ms = none
  memory : after.mem = before.mem
  regs : after.regs = before.regs.set .rax (before.regs.rax - 24#64)
  direction : after.flags.df = before.flags.df

set_option maxRecDepth 25000 in
set_option maxHeartbeats 10000000 in
theorem capacityReplay {start : Invocation} (entry : Entry start) {s : Cpu} (arguments : ArgumentValues start s)
    (before : s.rip = start.place.code + 40#64) :
    ∃ final, Path start.place.code (capacityTrace start) s final ∧ CapacityAt start s final := by
  let sub := subtractHeader s
  have atSub : sub.rip = start.place.code + 44#64 := by
    change s.rip + 4#64 = _
    rw [before, BitVec.add_assoc] <;> rfl
  have p0 := fetchOnlyRow (before := s) (after := sub) entry checkedCapacity.1 arguments.original.cells
    before arguments.running arguments.running (subtractConstant s arguments.running .rax 24 4) rfl
  have carry : Cc.b.eval sub.flags = decide (start.place.capacity < 24) := by
    change (Flags.sub .q s.regs.rax 24#64 s.flags).cf = _
    rw [carryOfSub, arguments.remaining]
    rfl
  let first := sub.setRip (start.place.code + BitVec.ofNat 64 (if Cc.b.eval sub.flags then 505 else 44 + 6))
  have p1 := conditionalRow entry checkedCapacity.2.1 atSub arguments.running arguments.original.cells
    (show BitVec.ofNat 64 (44 + 6) + 455 = BitVec.ofNat 64 505 by decide +kernel) (by decide : 505 < 567)
  change Path start.place.code _ sub first at p1
  by_cases small : start.place.capacity < 24
  · have refuse : start.place.capacity < 24 + start.place.length := by omega
    refine ⟨first, ?_, ⟨?_, arguments.running, rfl, rfl, rfl⟩⟩
    · simpa only [capacityTrace, small, ite_true, List.cons_append, List.nil_append] using p0.append p1
    · change start.place.code + BitVec.ofNat 64 (if Cc.b.eval sub.flags then 505 else 44 + 6) = _
      simp only [carry, small, refuse, decide_true, ite_true]
  · have atFirst : first.rip = start.place.code + 50#64 := by
      change start.place.code + BitVec.ofNat 64 (if Cc.b.eval sub.flags then 505 else 44 + 6) = _
      simp only [carry, small, decide_false, Bool.false_eq_true, ite_false]
    let cmp := checkWidth first
    have atCmp : cmp.rip = start.place.code + 53#64 := by
      change first.rip + 3#64 = _
      rw [atFirst, BitVec.add_assoc] <;> rfl
    have p2 := fetchOnlyRow (before := first) (after := cmp) entry checkedCapacity.2.2.1 arguments.original.cells
      atFirst arguments.running arguments.running (compareWordRegs first arguments.running .rax .r13 3) rfl
    let final := cmp.setRip (start.place.code + BitVec.ofNat 64 (if Cc.b.eval cmp.flags then 505 else 53 + 6))
    have p3 := conditionalRow entry checkedCapacity.2.2.2.1 atCmp arguments.running arguments.original.cells
      (show BitVec.ofNat 64 (53 + 6) + 446 = BitVec.ofNat 64 505 by decide +kernel) (by decide : 505 < 567)
    change Path start.place.code _ cmp final at p3
    have checked : Cc.b.eval cmp.flags = decide (start.place.capacity < 24 + start.place.length) := by
      change (Flags.sub .q (s.regs.rax - 24#64) s.regs.r13 first.flags).cf = _
      rw [carryOfSub, BitVec.toNat_sub_of_le (show (24#64).toNat ≤ s.regs.rax.toNat by
        rw [arguments.remaining]; change 24 ≤ start.place.capacity; omega), arguments.remaining, arguments.requested]
      congr 1
      apply propext
      change start.place.capacity - 24 < start.place.length ↔ _
      omega
    refine ⟨final, ?_, ⟨?_, arguments.running, rfl, rfl, rfl⟩⟩
    · simpa only [capacityTrace, small, ite_false, List.cons_append, List.nil_append] using
        p0.append (p1.append (p2.append p3))
    · change start.place.code + BitVec.ofNat 64 (if Cc.b.eval cmp.flags then 505 else 53 + 6) = _
      rw [checked]
      split <;> simp_all

end Snappy.FrameUncompress.X86_64

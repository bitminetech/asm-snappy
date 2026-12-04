import SnappyProofs.FrameCompress.X86_64Callable
import SnappyProofs.FrameCompress.X86_64LoopPair
import SnappyProofs.FrameCompress.X86_64TraceAlignment

namespace Snappy.FrameCompress.X86_64

open X86

private theorem CompleteTrace.toLinked {base stop : Val} {s t : Cpu} {n : Nat} {trace : List Observation}
    (run : CompleteTrace base stop s t n trace) : LinkedPath base s t trace := by
  induction run with
  | returned _ last => exact .more last (.done _)
  | more _ first _ ih => exact .more first ih

theorem call_relative {s t u v : Invocation} {n m : Nat} {left right : List Observation}
    (rawRelative : EncoderRelative) (e1 : Entry s) (e2 : Entry t) (same : publicEq s t)
    (run1 : completed s u n left) (run2 : completed t v m right) :
    n = m ∧ left = right ∧ sameOutcome u v := by
  obtain ⟨count1, closed1⟩ := functional_determinism e1 run1
  obtain ⟨count2, closed2⟩ := functional_determinism e2 run2
  have place : s.place = t.place := same
  have returned : u.cpu.rip = v.cpu.rip := closed1.abi.1.trans
    ((congrArg Placement.caller place).trans closed2.abi.1.symm)
  have refuse : capacityRefused s ↔ capacityRefused t := by simp only [capacityRefused, place]
  have firstRows : prefixTrace s = prefixTrace t := by simp only [prefixTrace, place]
  have tail : refusalTrace s = refusalTrace t := by simp only [refusalTrace, place]
  have finish (observed : left.map Observation.accesses = right.map Observation.accesses)
      (result : sameOutcome u v) : n = m ∧ left = right ∧ sameOutcome u v := by
    have path1 := run1.2.2.toLinked
    have path2 := run2.2.2.toLinked
    have base := congrArg Placement.code place
    rw [← base] at path2
    have trace := path1.same_with_accesses path2 returned observed
    exact ⟨count1.trans (trace ▸ count2.symm), trace, result⟩
  rcases closed1.schedule with ⟨refusal1, seen1⟩ | ⟨okay1, ⟨framed1, rows1, schedule1, size1, data1, seen1⟩⟩
  · rcases closed2.schedule with ⟨refusal2, seen2⟩ | ⟨okay2, _⟩
    · have status1 : u.cpu.regs.rax = 1#64 := by
        rcases closed1.reference.2 with h | h
        · exact h.2
        · exact (h.1 refusal1).elim
      have status2 : v.cpu.regs.rax = 1#64 := by
        rcases closed2.reference.2 with h | h
        · exact h.2
        · exact (h.1 refusal2).elim
      apply finish (by rw [seen1, seen2, firstRows, tail])
      exact ⟨status1.trans status2.symm, returned, fun never => ((by decide : (1#64 : Val) ≠ 0#64) (status1.symm.trans never)).elim⟩
    · exact (okay2 (refuse.mp refusal1)).elim
  · rcases closed2.schedule with ⟨refusal2, _⟩ | ⟨okay2, ⟨framed2, rows2, schedule2, size2, data2, seen2⟩⟩
    · exact (okay1 (refuse.mpr refusal2)).elim
    · obtain ⟨rfl, rfl⟩ := schedule1.relative place e1 e2 rawRelative schedule2
      have status1 : u.cpu.regs.rax = 0#64 := by
        rcases closed1.reference.2 with h | h
        · exact (okay1 h.1).elim
        · exact h.2.1
      have status2 : v.cpu.regs.rax = 0#64 := by
        rcases closed2.reference.2 with h | h
        · exact (okay2 h.1).elim
        · exact h.2.1
      have same1 : withCpu s u.cpu = u := by
        have layout := run1.1
        have mapped := run1.2.1
        cases u
        simp only [withCpu, Invocation.mk.injEq]; exact ⟨layout.symm, mapped.symm, True.intro⟩
      have same2 : withCpu t v.cpu = v := by
        have layout := run2.1
        have mapped := run2.2.1
        cases v
        simp only [withCpu, Invocation.mk.injEq]; exact ⟨layout.symm, mapped.symm, True.intro⟩
      apply finish (by rw [seen1, seen2, firstRows, place])
      exact ⟨status1.trans status2.symm, returned, fun _ =>
        ⟨same1 ▸ same2 ▸ size1.trans size2.symm, same1 ▸ same2 ▸ data1.trans data2.symm⟩⟩

end Snappy.FrameCompress.X86_64

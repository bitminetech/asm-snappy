import SnappyProofs.CompressBlock.ARM64CopySplit

namespace Snappy.CompressBlock.ARM64
open Arm64

/-- Results of emitting the full fragments before the final copy tag. -/
structure CopyFragments where
  memory : Memory
  cursor : Addr
  remaining : Nat

def fragmentSchedule (m : Memory) (dst offset : Addr) (length : Nat) : CopyFragments :=
  if h : 68 ≤ length then
    fragmentSchedule (fixedCopyMemory m dst offset 254) (dst + 3) offset (length - 64)
  else if 64 < length then
    ⟨fixedCopyMemory m dst offset 238, dst + 3, length - 60⟩
  else
    ⟨m, dst, length⟩
termination_by length

structure FragmentGrant (base : Addr) (mem : Memory) (dst : Addr) : Prop where
  tagWrite : mem.canWrite dst 1 = true
  offsetWrite : mem.canWrite (dst + 1) 2 = true
  tagOutside : OutsideCode base dst
  lowOutside : OutsideCode base (dst + 1#64)
  highOutside : OutsideCode base (dst + 2#64)

def FragmentAccess (base : Addr) (m : Memory) (dst offset : Addr) (length : Nat) : Prop :=
  HasImage base m ∧
    if h : 68 ≤ length then
      FragmentGrant base m dst ∧
        FragmentAccess base (fixedCopyMemory m dst offset 254) (dst + 3) offset (length - 64)
    else if 64 < length then FragmentGrant base m dst
    else True
termination_by length

private theorem regSame {s st : State} (regs : st.regs = s.regs) (i : BitVec 5) :
    st.readReg64 (.gpr i) = s.readReg64 (.gpr i) := by
  simp only [State.readReg64, regs]

private theorem subtraction (x y : Addr) (small : y.toNat ≤ x.toNat) :
    (x - y).toNat = x.toNat - y.toNat :=
  BitVec.toNat_sub_of_le small

/-- The fetched copy loop emits every full fragment and any extra
60-byte fragment, leaving a final copy of 4 to 64 bytes. -/
theorem copy_fragment_loop {base : Addr} {s : State} {length : Nat}
    (running : s.status = .Running) (pc : s.pc = base + 344#64)
    (value : (s.readReg64 .x17).toNat = length) (minimum : 4 ≤ length)
    (access : FragmentAccess base s.mem (s.readReg64 .x5) (s.readReg64 .x16) length) :
    ∃ st, EmitWithin base s st (length + 8) ∧ st.pc = base + 396#64 ∧ st.status = .Running ∧
      st.mem = (fragmentSchedule s.mem (s.readReg64 .x5) (s.readReg64 .x16) length).memory ∧
      st.readReg64 .x5 = (fragmentSchedule s.mem (s.readReg64 .x5) (s.readReg64 .x16) length).cursor ∧
      (st.readReg64 .x17).toNat =
        (fragmentSchedule s.mem (s.readReg64 .x5) (s.readReg64 .x16) length).remaining ∧
      st.readReg64 .x16 = s.readReg64 .x16 ∧
      4 ≤ (st.readReg64 .x17).toNat ∧ (st.readReg64 .x17).toNat ≤ 64 := by
  induction length using Nat.strongRecOn generalizing s with
  | _ len ih =>
    rw [FragmentAccess] at access
    obtain ⟨loaded, permissions⟩ := access
    by_cases full : 68 ≤ len
    · simp only [full, ↓reduceDIte] at permissions
      obtain ⟨grant, restGrant⟩ := permissions
      obtain ⟨st, step, stepPC, run, mem, cursor, offset, rest⟩ :=
        copy_full_fragment loaded running pc (by omega) grant.tagWrite grant.offsetWrite
          grant.tagOutside grant.lowOutside grant.highOutside
      have restLen : (st.readReg64 .x17).toNat = len - 64 := by
        rw [rest, subtraction _ _ (by change 64 ≤ (s.readReg64 .x17).toNat; omega), value]
        rfl
      have access' : FragmentAccess base st.mem (st.readReg64 .x5) (st.readReg64 .x16) (len - 64) := by
        rw [mem, cursor, offset]
        exact restGrant
      obtain ⟨done, runRest, finalPC, finalRun, finalMem, finalCursor, finalLen, finalOffset, lower, upper⟩ :=
        ih (len - 64) (by omega) run (stepPC.trans pc) restLen (by omega) access'
      rw [mem, cursor, offset] at finalMem finalCursor finalLen
      rw [fragmentSchedule, dite_eq_left full]
      exact ⟨done, (step.within.append runRest).weaken (by omega), finalPC, finalRun, finalMem, finalCursor,
        finalLen, finalOffset.trans offset, lower, upper⟩
    · have short : CopyCheck.fullFragment.taken (s.readReg64 CopyCheck.fullFragment.reg) := by
        change (s.readReg64 .x17).toNat < 68
        omega
      obtain ⟨guarded, guard, memA, liveA, regsA, afterGuard⟩ := copy_guard .fullFragment loaded running pc
      have guardPC : guarded.pc = base + 372#64 := by
        rw [afterGuard, ite_eq_left short, pc, BitVec.add_assoc, BitVec.add_assoc]
        rfl
      have loadedA : HasImage base guarded.mem := by rwa [memA]
      have cursorA : guarded.readReg64 .x5 = s.readReg64 .x5 := regSame regsA _
      have lenA : guarded.readReg64 .x17 = s.readReg64 .x17 := regSame regsA _
      have offA : guarded.readReg64 .x16 = s.readReg64 .x16 := regSame regsA _
      have lenNat : (guarded.readReg64 .x17).toNat = len := by rw [lenA, value]
      by_cases spare : 64 < len
      · simp only [full, ↓reduceDIte, spare, ↓reduceIte] at permissions
        have grant : FragmentGrant base guarded.mem (guarded.readReg64 .x5) := by
          rwa [memA, cursorA]
        obtain ⟨st, tail, tailPC, live, mem, curs, off, rem⟩ :=
          copy_spare_fragment loadedA liveA guardPC (by omega) grant.tagWrite grant.offsetWrite
            grant.tagOutside grant.lowOutside grant.highOutside
        have lenOut : (st.readReg64 .x17).toNat = len - 60 := by
          rw [rem, subtraction _ _ (by change 60 ≤ (guarded.readReg64 .x17).toNat; omega), lenNat]
          rfl
        rw [fragmentSchedule, dite_eq_right full, ite_eq_left spare]
        rw [memA, cursorA, offA] at mem
        rw [cursorA] at curs
        rw [offA] at off
        exact ⟨st, (guard.append tail).within.weaken (by omega), tailPC, live, mem, curs, lenOut, off, by omega, by omega⟩
      · have tiny : CopyCheck.finalFragment.taken (guarded.readReg64 CopyCheck.finalFragment.reg) := by
          change (guarded.readReg64 .x17).toNat ≤ 64
          omega
        obtain ⟨st, tail, memB, liveB, regsB, afterTail⟩ :=
          copy_guard .finalFragment loadedA liveA guardPC
        have donePC : st.pc = base + 396#64 := by
          rw [afterTail, ite_eq_left tiny, guardPC, BitVec.add_assoc, BitVec.add_assoc]
          rfl
        have lenOut : (st.readReg64 .x17).toNat = len := by
          rw [show st.readReg64 .x17 = guarded.readReg64 .x17 from regSame regsB _, lenNat]
        rw [fragmentSchedule, dite_eq_right full, ite_eq_right spare]
        exact ⟨st, (guard.append tail).within.weaken (by omega), donePC, liveB, memB.trans memA,
          (regSame regsB _).trans cursorA, lenOut, (regSame regsB _).trans offA, by omega, by omega⟩

end Snappy.CompressBlock.ARM64

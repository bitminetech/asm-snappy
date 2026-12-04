import SnappyProofs.FrameCompress.ARM64CopyInvariant

namespace Snappy.FrameCompress.ARM64

open Arm64

set_option maxRecDepth 20000
set_option maxHeartbeats 12000000

def Schedule.copyTail (base : Addr) (raw : Bool) (source out : Addr) (done : Nat) :
    Nat → List Snappy.UncompressBlock.ARM64.Access
  | 0 => byteGuard base raw
  | more + 1 => byteGuard base raw ++
      copyCycle base raw false (source + BitVec.ofNat 64 done) (out + BitVec.ofNat 64 done) ++
      copyTail base raw source out (done + 1) more

def Schedule.copyWide (base : Addr) (raw : Bool) (source out : Addr) (done remaining : Nat) :
    List Snappy.UncompressBlock.ARM64.Access :=
  wideGuard base raw ++
    if remaining < 8 then copyTail base raw source out done remaining
    else copyCycle base raw true (source + BitVec.ofNat 64 done) (out + BitVec.ofNat 64 done) ++
      copyWide base raw source out (done + 8) (remaining - 8)
termination_by remaining
decreasing_by omega

def Schedule.copyChunk (base : Addr) (raw : Bool) (source out : Addr) (bytes : Nat) :
    List Snappy.UncompressBlock.ARM64.Access :=
  copyWide base raw source out 0 bytes ++ if raw then [] else [fetch base 340]

private theorem CopyProgress.setPC {initial s : State} {done : Nat}
    (work : CopyProgress initial s done) (pc : Addr) : CopyProgress initial (s.setPC pc) done :=
  ⟨work.source, work.destination, work.remaining, work.output, work.outside, work.permissions,
    work.registers, work.sp, work.status, work.vectors⟩

private theorem CopyProgress.wideCheck {initial s : State} {done : Nat}
    (work : CopyProgress initial s done) (raw : Bool) (base : Addr) : CopyProgress initial (chooseWide raw base s) done :=
  ⟨work.source, work.destination, work.remaining, work.output, work.outside, work.permissions,
    work.registers, work.sp, work.status, work.vectors⟩

private theorem copyTail {base : Addr} {initial : State} (entry : CopyGrants base initial) (raw : Bool)
    (running : initial.status = .Running) (remaining : Nat) {current : State} {done : Nat}
    (work : CopyProgress initial current done) (length : copyLength current = remaining)
    (image : Loaded base current.mem) (pc : current.pc = pcAt base (copyTop raw false)) :
    ∃ final count, LocalPath base count
      (Schedule.copyTail base raw (initial.readReg64 .x12) (initial.readReg64 .x24) done remaining) current final ∧ count ≤ 5 * remaining + 1 ∧
      final.pc = pcAt base (copyEnd raw) ∧ Loaded base final.mem ∧ CopyProgress initial final (copyLength initial) := by
  induction remaining using Nat.strongRecOn generalizing current done with
  | ind remaining ih =>
    let tested := chooseByte raw base current
    have test := checkByte raw image (work.status.trans running) pc
    have checked : CopyProgress initial tested done := work.setPC _
    have left := work.remaining
    have count : (tested.readReg64 .x9).toNat = remaining := length
    by_cases empty : remaining = 0
    · have zero : current.readReg64 .x9 = 0#64 := by
        apply BitVec.eq_of_toNat_eq
        exact length.trans empty
      have finished : done = copyLength initial := by omega
      have atExit : tested.pc = pcAt base (copyEnd raw) := by simp [tested, chooseByte, zero, State.setPC]
      exact ⟨tested, 1, by simpa only [empty, Schedule.copyTail] using test,
        by simp, atExit, image, finished ▸ checked⟩
    · have nonzero : current.readReg64 .x9 ≠ 0#64 := by
        intro zero
        have size := congrArg BitVec.toNat zero
        exact empty (length.symm.trans size)
      have atMove : tested.pc = pcAt base (copyAt raw false) := by simp [tested, chooseByte, nonzero, State.setPC]
      have fits : transferBytes false ≤ copyLength tested := by
        change 1 ≤ (tested.readReg64 .x9).toNat
        omega
      obtain ⟨readable, writable, apart⟩ := copyAccess entry checked false fits
      obtain ⟨moved, keptImage⟩ := oneCopyCycle (s := tested) raw false image (checked.status.trans running)
        atMove readable writable apart
      let next := copiedOnce raw false base tested
      have nextWork : CopyProgress initial next (done + 1) := copiedProgress entry checked raw false fits
      have nextRemaining := nextWork.remaining
      have size : copyLength next = remaining - 1 := by omega
      obtain ⟨final, ticks, replay, bound, endPC, finalImage, finished⟩ :=
        ih (remaining - 1) (by omega) nextWork size keptImage (by rfl)
      refine ⟨final, 5 + ticks, ?_, by omega, endPC, finalImage, finished⟩
      rw [checked.source, checked.destination] at moved
      cases remaining with
      | zero => contradiction
      | succ remaining =>
        change LocalPath base (5 + ticks) (Schedule.copyTail base raw (initial.readReg64 .x12)
          (initial.readReg64 .x24) done (remaining + 1)) current final
        simpa only [Schedule.copyTail, copySource, copyDestination, Nat.add_sub_cancel] using
          (test.append moved).append replay

private theorem copyWide {base : Addr} {initial : State} (entry : CopyGrants base initial) (raw : Bool)
    (running : initial.status = .Running) (remaining : Nat) {current : State} {done : Nat}
    (work : CopyProgress initial current done) (length : copyLength current = remaining)
    (image : Loaded base current.mem) (pc : current.pc = pcAt base (copyTop raw true)) :
    ∃ final count, LocalPath base count
      (Schedule.copyWide base raw (initial.readReg64 .x12) (initial.readReg64 .x24) done remaining) current final ∧ count ≤ 6 * remaining + 3 ∧
      final.pc = pcAt base (copyEnd raw) ∧ Loaded base final.mem ∧ CopyProgress initial final (copyLength initial) := by
  induction remaining using Nat.strongRecOn generalizing current done with
  | ind remaining ih =>
    let tested := chooseWide raw base current
    have guarded := checkWide raw image (work.status.trans running) pc
    have checked : CopyProgress initial tested done := work.wideCheck raw base
    have left := work.remaining
    have count : (current.readReg64 .x9).toNat = remaining := length
    by_cases short : remaining < 8
    · have atTail : tested.pc = pcAt base (copyTop raw false) := by simp [tested, chooseWide, count, short, State.setPC]
      obtain ⟨final, ticks, path, bound, endPC, finalImage, finished⟩ :=
        copyTail entry raw running remaining checked length image atTail
      refine ⟨final, 2 + ticks, ?_, by omega, endPC, finalImage, finished⟩
      rw [Schedule.copyWide, ite_eq_left short]
      exact guarded.append path
    · have atMove : tested.pc = pcAt base (copyAt raw true) := by simp [tested, chooseWide, count, short, State.setPC]
      have fits : transferBytes true ≤ copyLength tested := by
        change 8 ≤ (current.readReg64 .x9).toNat
        omega
      obtain ⟨readable, writable, apart⟩ := copyAccess entry checked true fits
      obtain ⟨moved, keptImage⟩ := oneCopyCycle (s := tested) raw true image (checked.status.trans running)
        atMove readable writable apart
      let next := copiedOnce raw true base tested
      have nextWork : CopyProgress initial next (done + 8) := copiedProgress entry checked raw true fits
      have nextRemaining := nextWork.remaining
      have size : copyLength next = remaining - 8 := by omega
      obtain ⟨final, ticks, replay, bound, endPC, finalImage, finished⟩ :=
        ih (remaining - 8) (by omega) nextWork size keptImage (by rfl)
      refine ⟨final, 6 + ticks, ?_, by omega, endPC, finalImage, finished⟩
      rw [checked.source, checked.destination] at moved
      rw [Schedule.copyWide, ite_eq_right short]
      simpa only [copySource, copyDestination, List.append_assoc] using
        (guarded.append moved).append replay

private theorem leaveCompressedCopy {base : Addr} {s : State} (image : Loaded base s.mem)
    (running : s.status = .Running) (pc : s.pc = base + 340#64) :
    LocalPath base 1 [Schedule.fetch base 340] s (s.setPC (base + 416#64)) := by
  have action : (program base).evalInst (.b 76#64) s = s.setPC (base + 416#64) := by
    change s.setPC (s.pc + 76#64) = _
    rw [pc, BitVec.add_assoc]
    rfl
  have path := LocalPath.one ⟨85, by decide⟩ pc (by decide +kernel) image running action
  simpa [Schedule.fetch, instructionAccess, Snappy.UncompressBlock.ARM64.instructionAccess, pc] using path

/-- Both representations copy from their independently granted source slice.
All result bytes agree with that source and every cell outside the output is preserved. -/
theorem copyChunk_observed {base : Addr} {s : State} (entry : CopyGrants base s) (raw : Bool)
    (running : s.status = .Running) (image : Loaded base s.mem)
    (pc : s.pc = pcAt base (copyTop raw true)) :
    ∃ final count, LocalPath base count
      (Schedule.copyChunk base raw (s.readReg64 .x12) (s.readReg64 .x24) (copyLength s)) s final ∧ count ≤ 6 * copyLength s + 4 ∧
      final.pc = base + 416#64 ∧ Loaded base final.mem ∧ CopyProgress s final (copyLength s) := by
  obtain ⟨done, ticks, actual, bound, endPC, preserved, bytes⟩ :=
    copyWide entry raw running (copyLength s) (CopyProgress.initial s) rfl image pc
  cases raw
  · have jump := leaveCompressedCopy preserved (bytes.status.trans running) endPC
    exact ⟨done.setPC (base + 416#64), ticks + 1, by simpa only [Schedule.copyChunk, Bool.false_eq_true, ite_false] using actual.append jump,
      by omega, rfl, preserved, bytes.setPC _⟩
  · exact ⟨done, ticks, by simpa only [Schedule.copyChunk, ite_true, List.append_nil] using actual,
      by omega, endPC, preserved, bytes⟩

theorem copyChunk {base : Addr} {s : State} (entry : CopyGrants base s) (raw : Bool)
    (running : s.status = .Running) (image : Loaded base s.mem)
    (pc : s.pc = pcAt base (copyTop raw true)) :
    ∃ final count rows, LocalPath base count rows s final ∧ count ≤ 6 * copyLength s + 4 ∧
      final.pc = base + 416#64 ∧ Loaded base final.mem ∧ CopyProgress s final (copyLength s) := by
  obtain ⟨final, ticks, path, bound, edge, loaded, progress⟩ := copyChunk_observed entry raw running image pc
  exact ⟨final, ticks, _, path, bound, edge, loaded, progress⟩

end Snappy.FrameCompress.ARM64

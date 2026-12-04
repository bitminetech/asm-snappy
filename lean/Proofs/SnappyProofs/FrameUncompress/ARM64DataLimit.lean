import SnappyProofs.FrameUncompress.ARM64DataView

namespace Snappy.FrameUncompress.ARM64

open Arm64

set_option maxRecDepth 22000
set_option maxHeartbeats 5000000

def lengthRoute (count quota : Nat) (allowed : Addr) : Addr :=
  if 65536 < count then 520#64 else if quota < count then 544#64 else allowed

def rawLimits (base : Addr) (s : State) : State :=
  let checked := lengthTest base s .x14 65536#64 220#64 520#64
  if 65536 < (s.readReg64 .x14).toNat then checked
  else lengthTest base checked .x14 (checked.readReg64 .x15) 228#64 544#64

theorem checkRawLimits {base : Addr} {s : State} (image : Loaded base s.mem) (running : s.status = .Running)
    (pc : s.pc = base + 212#64) :
    ∃ rows, WrapperSteps base rows s (rawLimits base s) ∧ rows.length ≤ 4 ∧
      (rawLimits base s).pc = base + lengthRoute (s.readReg64 .x14).toNat (s.readReg64 .x15).toNat 228#64 ∧
      rows.map (fun row => row.1.val) = (if 65536 < (s.readReg64 .x14).toNat then [53, 54] else [53, 54, 55, 56]) := by
  obtain ⟨rows, firstPath, count, firstSites⟩ := checkMaximumRaw image running pc
  let first := lengthTest base s .x14 65536#64 220#64 520#64
  by_cases tooLong : 65536 < (s.readReg64 .x14).toNat
  · refine ⟨rows, ?_, by omega, ?_, ?_⟩
    · simpa only [rawLimits, ite_eq_left tooLong] using firstPath
    · simp [rawLimits, tooLong, lengthRoute, lengthTest, State.setPC]
    · simpa only [ite_eq_left tooLong] using firstSites
  · have nextPC : first.pc = base + 220#64 := by simp [first, lengthTest, tooLong, State.setPC]
    obtain ⟨suffix, next, rest, secondSites⟩ := checkRemainingRaw (s := first) image running nextPC
    refine ⟨rows ++ suffix, ?_, by simp [count, rest], ?_, ?_⟩
    · simpa only [rawLimits, ite_eq_right tooLong] using firstPath.append next
    · have lim : first.readReg64 .x15 = s.readReg64 .x15 := rfl
      have size : first.readReg64 .x14 = s.readReg64 .x14 := rfl
      change (rawLimits base s).pc = _
      unfold rawLimits
      rw [ite_eq_right tooLong]
      change base + (if (first.readReg64 .x15).toNat < (first.readReg64 .x14).toNat
        then 544#64 else 228#64) = _
      rw [lim, size]
      simp [lengthRoute, tooLong]
    · rw [List.map_append, firstSites, secondSites, ite_eq_right tooLong] <;> rfl

def compressedLimits (base : Addr) (s : State) : State :=
  let checked := lengthTest base s .x4 65536#64 316#64 520#64
  let remaining := remainingOutput checked
  if 65536 < (s.readReg64 .x4).toNat then checked
  else lengthTest base remaining .x4 (remaining.readReg64 .x15) 328#64 544#64

theorem checkCompressedLimits {base : Addr} {s : State} (image : Loaded base s.mem) (running : s.status = .Running)
    (pc : s.pc = base + 308#64) (within : (s.readReg64 .x25).toNat ≤ (s.readReg64 .x21).toNat) :
    ∃ rows, WrapperSteps base rows s (compressedLimits base s) ∧ rows.length ≤ 5 ∧
      (compressedLimits base s).pc = base + lengthRoute (s.readReg64 .x4).toNat
        ((s.readReg64 .x21).toNat - (s.readReg64 .x25).toNat) 328#64 ∧
      rows.map (fun row => row.1.val) = (if 65536 < (s.readReg64 .x4).toNat then [77, 78] else [77, 78, 79, 80, 81]) := by
  obtain ⟨rows, firstPath, count, firstSites⟩ := checkMaximumCompressed image running pc
  let first := lengthTest base s .x4 65536#64 316#64 520#64
  let remaining := remainingOutput first
  by_cases tooLong : 65536 < (s.readReg64 .x4).toNat
  · refine ⟨rows, ?_, by omega, ?_, ?_⟩
    · simpa only [compressedLimits, ite_eq_left tooLong] using firstPath
    · simp [compressedLimits, tooLong, lengthRoute, lengthTest, State.setPC]
    · simpa only [ite_eq_left tooLong] using firstSites
  · have nextPC : first.pc = base + 316#64 := by simp [first, lengthTest, tooLong, State.setPC]
    obtain ⟨suffix, next, rest, secondSites⟩ := checkRemainingCompressed (s := first) image running nextPC
    refine ⟨rows ++ suffix, ?_, by simp [count, rest], ?_, ?_⟩
    · simpa only [compressedLimits, ite_eq_right tooLong] using firstPath.append next
    · have room : (remaining.readReg64 .x15).toNat = (s.readReg64 .x21).toNat - (s.readReg64 .x25).toNat := by
        change (s.readReg64 .x21 - s.readReg64 .x25).toNat = _
        exact BitVec.toNat_sub_of_le within
      have size : remaining.readReg64 .x4 = s.readReg64 .x4 := rfl
      unfold compressedLimits
      rw [ite_eq_right tooLong]
      change base + (if (remaining.readReg64 .x15).toNat < (remaining.readReg64 .x4).toNat
        then 544#64 else 328#64) = _
      rw [room, size]
      simp [lengthRoute, tooLong]
    · rw [List.map_append, firstSites, secondSites, ite_eq_right tooLong] <;> rfl

end Snappy.FrameUncompress.ARM64

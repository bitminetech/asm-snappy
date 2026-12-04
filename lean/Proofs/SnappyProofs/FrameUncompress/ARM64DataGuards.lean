import SnappyProofs.FrameUncompress.ARM64DataSetup

namespace Snappy.FrameUncompress.ARM64

open Arm64
open Snappy.GetUncompressedLength.ARM64 (savePair store_pair)

set_option maxRecDepth 20000
set_option maxHeartbeats 4500000

private theorem checkMaximumEffect (base : Addr) (s : State) (r : Reg) :
    (program base).evalInst (.addSubImm .W64 .SUBS .xzr r 16 true) s = subtractFlags s .xzr r 65536#64 := by
  simp [Program.evalInst, execInstWithSvc, execAddSubImm, evalAddSub, subtractFlags,
    State.readReg, State.writeReg]

def lengthTest (base : Addr) (s : State) (r : Reg) (limit success failure : Addr) : State :=
  (subtractFlags s .xzr r limit).setPC
    (base + if limit.toNat < (s.readReg64 r).toNat then failure else success)

private theorem compareExit {base : Addr} {s : State} {r : Reg} {limit delta success failure : Addr} {site : Site}
    (pc : (subtractFlags s .xzr r limit).pc = address base site)
    (pass : BitVec.ofNat 64 (4 * site.val) + 4#64 = success)
    (fail : BitVec.ofNat 64 (4 * site.val) + delta = failure) :
    (program base).evalInst (.bCond .HI delta) (subtractFlags s .xzr r limit) =
      lengthTest base s r limit success failure := by
  simp only [branchAbove, lengthTest, pc, address, BitVec.add_assoc]
  by_cases exceeds : limit.toNat < (s.readReg64 r).toNat <;> simp only [exceeds, ite_true, ite_false, pass, fail]

theorem checkMaximumRaw {base : Addr} {s : State} (image : Loaded base s.mem) (running : s.status = .Running)
    (pc : s.pc = base + 212#64) :
    ∃ rows, WrapperSteps base rows s (lengthTest base s .x14 65536#64 220#64 520#64) ∧ rows.length = 2 ∧
      rows.map (fun row => row.1.val) = [53, 54] := by
  let compared := subtractFlags s .xzr .x14 65536#64
  have branchPC : compared.pc = base + 216#64 := by
    simp [compared, subtractFlags, State.advancePC, State.writeReg64, State.setPState, pc, BitVec.add_assoc]
  have first := WrapperSteps.one (s := s) ⟨53, by decide⟩ pc (by decide +kernel) image running
    (checkMaximumEffect base s .x14)
  have second := WrapperSteps.one (s := compared) ⟨54, by decide⟩ branchPC (by decide +kernel) image running
    (compareExit (site := ⟨54, by decide⟩) (delta := 304) (success := 220) (failure := 520) branchPC (by decide +kernel) (by decide +kernel))
  exact ⟨_, first.append second, rfl, rfl⟩

theorem checkMaximumCompressed {base : Addr} {s : State} (image : Loaded base s.mem) (running : s.status = .Running)
    (pc : s.pc = base + 308#64) :
    ∃ rows, WrapperSteps base rows s (lengthTest base s .x4 65536#64 316#64 520#64) ∧ rows.length = 2 ∧
      rows.map (fun row => row.1.val) = [77, 78] := by
  let compared := subtractFlags s .xzr .x4 65536#64
  have branchPC : compared.pc = base + 312#64 := by
    simp [compared, subtractFlags, State.advancePC, State.writeReg64, State.setPState, pc, BitVec.add_assoc]
  have first := WrapperSteps.one (s := s) ⟨77, by decide⟩ pc (by decide +kernel) image running
    (checkMaximumEffect base s .x4)
  have second := WrapperSteps.one (s := compared) ⟨78, by decide⟩ branchPC (by decide +kernel) image running
    (compareExit (site := ⟨78, by decide⟩) (delta := 208) (success := 316) (failure := 520) branchPC (by decide +kernel) (by decide +kernel))
  exact ⟨_, first.append second, rfl, rfl⟩

theorem checkRemainingRaw {base : Addr} {s : State} (image : Loaded base s.mem) (running : s.status = .Running)
    (pc : s.pc = base + 220#64) :
    ∃ rows, WrapperSteps base rows s (lengthTest base s .x14 (s.readReg64 .x15) 228#64 544#64) ∧ rows.length = 2 ∧
      rows.map (fun row => row.1.val) = [55, 56] := by
  let compared := subtractFlags s .xzr .x14 (s.readReg64 .x15)
  have branchPC : compared.pc = base + 224#64 := by
    simp [compared, subtractFlags, State.advancePC, State.writeReg64, State.setPState, pc, BitVec.add_assoc]
  have first := WrapperSteps.one (s := s) ⟨55, by decide⟩ pc (by decide +kernel) image running
    (subtractRegisters base s .xzr .x14 .x15)
  have second := WrapperSteps.one (s := compared) ⟨56, by decide⟩ branchPC (by decide +kernel) image running
    (compareExit (site := ⟨56, by decide⟩) (delta := 320) (success := 228) (failure := 544) branchPC (by decide +kernel) (by decide +kernel))
  exact ⟨_, first.append second, rfl, rfl⟩

theorem checkRemainingCompressed {base : Addr} {s : State} (image : Loaded base s.mem) (running : s.status = .Running)
    (pc : s.pc = base + 316#64) :
    ∃ rows, WrapperSteps base rows s (lengthTest base (remainingOutput s) .x4
      ((remainingOutput s).readReg64 .x15) 328#64 544#64) ∧ rows.length = 3 ∧
      rows.map (fun row => row.1.val) = [79, 80, 81] := by
  let remaining := remainingOutput s
  let compared := subtractFlags remaining .xzr .x4 (remaining.readReg64 .x15)
  have nextPC : remaining.pc = base + 320#64 := by
    simp [remaining, remainingOutput, State.advancePC, State.writeReg64, pc, BitVec.add_assoc]
  have branchPC : compared.pc = base + 324#64 := by
    simp [compared, subtractFlags, State.advancePC, State.writeReg64, State.setPState, nextPC, BitVec.add_assoc]
  have first := WrapperSteps.one (s := s) ⟨79, by decide⟩ pc (by decide +kernel) image running
    (subtractRegister base s .x15 .x21 .x25)
  have second := WrapperSteps.one (s := remaining) ⟨80, by decide⟩ nextPC (by decide +kernel) image running
    (subtractRegisters base remaining .xzr .x4 .x15)
  have third := WrapperSteps.one (s := compared) ⟨81, by decide⟩ branchPC (by decide +kernel) image running
    (compareExit (site := ⟨81, by decide⟩) (delta := 220) (success := 328) (failure := 544) branchPC (by decide +kernel) (by decide +kernel))
  exact ⟨_, first.append (second.append third), rfl, rfl⟩

def rawCopyReady (s : State) : State :=
  let target := (s.writeReg64 .x9 (s.readReg64 .x27 + s.readReg64 .x25)).advancePC
  (target.setMem (savePair .x9 .x14 (target.sp + 112#64) target)).advancePC

def rawSetupRows (s : State) : List Row :=
  [(⟨57, by decide⟩, s), (⟨58, by decide⟩, (s.writeReg64 .x9 (s.readReg64 .x27 + s.readReg64 .x25)).advancePC)]

theorem prepareRawCopy {base : Addr} {s : State} (image : Loaded base s.mem) (running : s.status = .Running)
    (pc : s.pc = base + 228#64) (aligned : s.spAligned = true) (writable : StackWritable s.mem s.sp)
    (apart : StackCodeSeparate base s.sp) :
    WrapperSteps base (rawSetupRows s) s (rawCopyReady s) ∧ Loaded base (rawCopyReady s).mem := by
  let target := (s.writeReg64 .x9 (s.readReg64 .x27 + s.readReg64 .x25)).advancePC
  have nextPC : target.pc = base + 232#64 := by
    simp [target, State.advancePC, State.writeReg64, pc, BitVec.add_assoc]
  have first := WrapperSteps.one (s := s) ⟨57, by decide⟩ pc (by decide +kernel) image running
    (addRegister base s .x9 .x27 .x25)
  have low : target.mem.canWrite (target.sp + 112#64) 8 = true := writable 112 (by decide)
  have high : target.mem.canWrite (target.sp + 112#64 + 8#64) 8 = true := by
    rw [BitVec.add_assoc, show 112#64 + 8#64 = 120#64 from rfl]
    exact writable 120 (by decide)
  have second := WrapperSteps.one (s := target) ⟨58, by decide⟩ nextPC (by decide +kernel) image running
    (store_pair (program base) target .x9 .x14 112 aligned low high)
  exact ⟨first.append second, loadedAfterPair (s := target) image apart 112 (by decide) .x9 .x14⟩

end Snappy.FrameUncompress.ARM64

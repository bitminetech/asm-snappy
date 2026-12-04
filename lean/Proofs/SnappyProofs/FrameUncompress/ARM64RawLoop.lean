import SnappyProofs.FrameUncompress.ARM64RawTransfer
import SnappyProofs.FrameUncompress.ARM64ChunkBounds

namespace Snappy.FrameUncompress.ARM64

open Arm64

set_option maxRecDepth 20000
set_option maxHeartbeats 4500000

def loopTop (wide : Bool) : Addr := if wide then 236#64 else 260#64

def wideCheck (base : Addr) (s : State) : State :=
  (subtractFlags s .xzr .x14 8#64).setPC
    (base + if (s.readReg64 .x14).toNat < 8 then 260#64 else 244#64)

def wideCheckRows (s : State) : List Row :=
  [(⟨59, by decide⟩, s), (⟨60, by decide⟩, subtractFlags s .xzr .x14 8#64)]

theorem checkWide {base : Addr} {s : State} (image : Loaded base s.mem) (running : s.status = .Running)
    (pc : s.pc = base + 236#64) :
    WrapperSteps base (wideCheckRows s) s (wideCheck base s) := by
  let compared := subtractFlags s .xzr .x14 8#64
  have branchPC : compared.pc = base + 240#64 := by
    simp [compared, subtractFlags, State.advancePC, State.writeReg64, State.setPState, pc, BitVec.add_assoc]
  have first := WrapperSteps.one (s := s) ⟨59, by decide⟩ pc (by decide +kernel) image running
    (subtractImmediate base s .xzr .x14 8)
  have effect : (program base).evalInst (.bCond .CC 20) compared = wideCheck base s := by
    have branch := branchBelow base s .xzr .x14 8#64 20
    change (program base).evalInst (.bCond .CC 20) compared = compared.setPC
      (compared.pc + if (s.readReg64 .x14).toNat < 8 then 20#64 else 4#64) at branch
    rw [branch, branchPC]
    by_cases short : (s.readReg64 .x14).toNat < 8 <;> simp [wideCheck, compared, short, BitVec.add_assoc]
  have second := WrapperSteps.one (s := compared) ⟨60, by decide⟩ branchPC (by decide +kernel) image running effect
  exact first.append second

def byteCheck (base : Addr) (s : State) : State :=
  s.setPC (base + if s.readReg64 .x14 = 0#64 then 280#64 else 264#64)

theorem checkByte {base : Addr} {s : State} (image : Loaded base s.mem) (running : s.status = .Running)
    (pc : s.pc = base + 260#64) :
    WrapperSteps base [(⟨65, by decide⟩, s)] s (byteCheck base s) := by
  have action : (program base).evalInst (.cbz .W64 false .x14 20) s = byteCheck base s := by
    by_cases empty : s.readReg64 .x14 = 0#64 <;>
      simp [Program.evalInst, execInstWithSvc, State.readReg, State.advancePC, State.setPC,
        byteCheck, empty, pc, BitVec.add_assoc]
  exact WrapperSteps.one ⟨65, by decide⟩ pc (by decide +kernel) image running action

def copySubtractSite (wide : Bool) : Site := if wide then ⟨63, by decide⟩ else ⟨68, by decide⟩
def copyRepeatSite (wide : Bool) : Site := if wide then ⟨64, by decide⟩ else ⟨69, by decide⟩
private def repeatDelta (wide : Bool) : Addr := if wide then -20#64 else -16#64

private theorem loopInstructions (wide : Bool) :
    decoded (copySubtractSite wide) = some (.addSubImm .W64 .SUB .x14 .x14 (BitVec.ofNat 12 (transferBytes wide)) false) ∧
      decoded (copyRepeatSite wide) = some (.b (repeatDelta wide)) := by
  cases wide <;> decide +kernel

private theorem decrementNext (base : Addr) (wide : Bool) :
    address base (copySubtractSite wide) + 4#64 = address base (copyRepeatSite wide) := by
  cases wide <;> simp [address, copySubtractSite, copyRepeatSite, BitVec.add_assoc]

private theorem backwardAddress (base : Addr) (wide : Bool) :
    address base (copyRepeatSite wide) + repeatDelta wide = base + loopTop wide := by
  cases wide <;> simp [address, copyRepeatSite, repeatDelta, loopTop, BitVec.add_assoc]

def decremented (wide : Bool) (s : State) : State :=
  (s.writeReg64 .x14 (s.readReg64 .x14 - BitVec.ofNat 64 (transferBytes wide))).advancePC

def copiedOnce (base : Addr) (wide : Bool) (s : State) : State :=
  (decremented wide (writtenTransfer wide s)).setPC (base + loopTop wide)

def copyCycleRows (wide : Bool) (s : State) : List Row :=
  [(loadSite wide, s), (storeSite wide, fetchedTransfer wide s),
    (copySubtractSite wide, writtenTransfer wide s), (copyRepeatSite wide, decremented wide (writtenTransfer wide s))]

theorem oneCopyCycle {base : Addr} {s : State} (wide : Bool) (image : Loaded base s.mem)
    (running : s.status = .Running) (pc : s.pc = base + if wide then 244#64 else 264#64)
    (readable : s.mem.canRead (s.readReg64 .x12) (transferBytes wide) = true)
    (writable : s.mem.canWrite (s.readReg64 .x9) (transferBytes wide) = true)
    (apart : ∀ site : Site, ∀ lane < 4, ∀ offset < transferBytes wide,
      address base site + BitVec.ofNat 64 lane ≠ s.readReg64 .x9 + BitVec.ofNat 64 offset) :
    WrapperSteps base (copyCycleRows wide s) s (copiedOnce base wide s) ∧
      Loaded base (copiedOnce base wide s).mem := by
  have transfer := transferRows wide image running pc readable writable
  let written := writtenTransfer wide s
  let count := decremented wide written
  have afterWrite : Loaded base written.mem :=
    loadedOfCells image (transferPermissions wide s) (fun site lane known =>
      transferOutside wide s _ (apart site lane known))
  have nextPC : written.pc = address base (copySubtractSite wide) := by
    change s.pc + 4#64 + 4#64 = _
    rw [pc, BitVec.add_assoc, BitVec.add_assoc]
    cases wide <;> simp [address, copySubtractSite]
  have branchPC : count.pc = address base (copyRepeatSite wide) := by
    change written.pc + 4#64 = _
    rw [nextPC, decrementNext]
  have immediate : (BitVec.ofNat 12 (transferBytes wide)).zeroExtend 64 = BitVec.ofNat 64 (transferBytes wide) := by
    cases wide <;> decide +kernel
  have reduction : (program base).evalInst
      (.addSubImm .W64 .SUB .x14 .x14 (BitVec.ofNat 12 (transferBytes wide)) false) written = count := by
    rw [subtractConstant, immediate]
    rfl
  have third := WrapperSteps.one (s := written) (copySubtractSite wide) nextPC (loopInstructions wide).1 afterWrite running reduction
  have branch : (program base).evalInst (.b (repeatDelta wide)) count = copiedOnce base wide s := by
    change count.setPC (count.pc + repeatDelta wide) = count.setPC (base + loopTop wide)
    rw [branchPC, backwardAddress]
  have fourth := WrapperSteps.one (s := count) (copyRepeatSite wide) branchPC (loopInstructions wide).2 afterWrite running branch
  exact ⟨transfer.append (third.append fourth), afterWrite⟩

theorem leaveCopy {base : Addr} {s : State} (image : Loaded base s.mem) (running : s.status = .Running)
    (pc : s.pc = base + 280#64) :
    WrapperSteps base [(⟨70, by decide⟩, s)] s (s.setPC (base + 368#64)) := by
  have action : (program base).evalInst (.b 88) s = s.setPC (base + 368#64) := by
    change s.setPC (s.pc + 88#64) = _
    rw [pc, BitVec.add_assoc] <;> rfl
  exact WrapperSteps.one ⟨70, by decide⟩ pc (by decide +kernel) image running action

end Snappy.FrameUncompress.ARM64

import SnappyProofs.FrameCompress.ARM64Transfer

namespace Snappy.FrameCompress.ARM64

open Arm64
open Snappy.UncompressBlock.ARM64 (subtract_word)

private abbrev Site := Fin Image.arm64Words.length

def copyTop (raw wide : Bool) : Nat :=
  if raw then (if wide then 372 else 396) else if wide then 296 else 320

def copyAt (raw wide : Bool) : Nat := copyTop raw wide + if wide then 8 else 4

def copyEnd (raw : Bool) : Nat := if raw then 416 else 340

def pcAt (base : Addr) (offset : Nat) : Addr := base + BitVec.ofNat 64 offset

def siteAt (base : Addr) (site : Site) : Addr := pcAt base (4 * site.val)

private def checkSite (raw wide : Bool) : Site :=
  if raw then
    if wide then ⟨93, by decide⟩ else ⟨99, by decide⟩
  else
    if wide then ⟨74, by decide⟩ else ⟨80, by decide⟩

private def wideBranch (raw : Bool) : Site := if raw then ⟨94, by decide⟩ else ⟨75, by decide⟩

def Schedule.wideGuard (base : Addr) (raw : Bool) : List Snappy.UncompressBlock.ARM64.Access :=
  control base [copyTop raw true, copyTop raw true + 4]

def Schedule.byteGuard (base : Addr) (raw : Bool) : List Snappy.UncompressBlock.ARM64.Access :=
  [fetch base (copyTop raw false)]

def Schedule.copyCycle (base : Addr) (raw wide : Bool) (source out : Addr) :
    List Snappy.UncompressBlock.ARM64.Access :=
  transfer base (copyAt raw wide) (transferBytes wide) source out ++
    control base [copyAt raw wide + 8, copyAt raw wide + 12]

def chooseWide (raw : Bool) (base : Addr) (s : State) : State :=
  (compare s .xzr .x9 8#64).setPC
    (if (s.readReg64 .x9).toNat < 8 then pcAt base (copyTop raw false) else pcAt base (copyAt raw true))

def chooseByte (raw : Bool) (base : Addr) (s : State) : State :=
  s.setPC (if s.readReg64 .x9 = 0#64 then pcAt base (copyEnd raw) else pcAt base (copyAt raw false))

theorem checkWide {base : Addr} {s : State} (raw : Bool)
    (image : Loaded base s.mem) (running : s.status = .Running) (pc : s.pc = pcAt base (copyTop raw true)) :
    LocalPath base 2 (Schedule.wideGuard base raw) s (chooseWide raw base s) := by
  let compared := compare s .xzr .x9 8#64
  have comparePC : s.pc = siteAt base (checkSite raw true) := by cases raw <;> exact pc
  have branchPC : compared.pc = siteAt base (wideBranch raw) := by
    change s.pc + 4#64 = _
    rw [pc]
    cases raw <;> simp [pcAt, siteAt, copyTop, wideBranch, BitVec.add_assoc]
  have decodedCompare : decoded (checkSite raw true) = some (.addSubImm .W64 .SUBS .xzr .x9 8 false) := by
    cases raw <;> decide +kernel
  have decodedBranch : decoded (wideBranch raw) = some (.bCond .CC 20#64) := by
    cases raw <;> decide +kernel
  have first := LocalPath.one (checkSite raw true) comparePC decodedCompare image running
    (show (program base).evalInst (.addSubImm .W64 .SUBS .xzr .x9 8 false) s = compared by
      simp [Program.evalInst, execInstWithSvc, compared, compare, evalAddSub, State.readReg, State.writeReg])
  have effect : (program base).evalInst (.bCond .CC 20#64) compared = chooseWide raw base s := by
    cases raw
    · exact branchBelow base s .x9 .xzr 8#64 300#64 20#64 320#64 304#64 branchPC rfl rfl
    · exact branchBelow base s .x9 .xzr 8#64 376#64 20#64 396#64 380#64 branchPC rfl rfl
  have second := LocalPath.one (wideBranch raw) branchPC decodedBranch image running effect
  cases raw <;> simpa [Schedule.wideGuard, Schedule.control, Schedule.fetch, copyTop,
    instructionAccess, Snappy.UncompressBlock.ARM64.instructionAccess, pc, branchPC, siteAt, pcAt, wideBranch]
    using first.append second

theorem checkByte {base : Addr} {s : State} (raw : Bool)
    (image : Loaded base s.mem) (running : s.status = .Running) (pc : s.pc = pcAt base (copyTop raw false)) :
    LocalPath base 1 (Schedule.byteGuard base raw) s (chooseByte raw base s) := by
  have atTest : s.pc = siteAt base (checkSite raw false) := by cases raw <;> exact pc
  have decodedTest : decoded (checkSite raw false) = some (.cbz .W64 false .x9 20#64) := by
    cases raw <;> decide +kernel
  have effect : (program base).evalInst (.cbz .W64 false .x9 20#64) s = chooseByte raw base s := by
    by_cases empty : s.readReg64 .x9 = 0#64 <;> cases raw <;>
      simp [Program.evalInst, execInstWithSvc, State.readReg, State.advancePC, State.setPC,
        chooseByte, empty, pc, pcAt, copyEnd, copyAt, copyTop, BitVec.add_assoc]
  have path := LocalPath.one (checkSite raw false) atTest decodedTest image running effect
  simpa [Schedule.byteGuard, Schedule.fetch, instructionAccess, Snappy.UncompressBlock.ARM64.instructionAccess,
    pc, pcAt] using path

private def subtractSite (raw wide : Bool) : Site :=
  if raw then (if wide then ⟨97, by decide⟩ else ⟨102, by decide⟩)
  else if wide then ⟨78, by decide⟩ else ⟨83, by decide⟩

private def repeatSite (raw wide : Bool) : Site :=
  if raw then (if wide then ⟨98, by decide⟩ else ⟨103, by decide⟩)
  else if wide then ⟨79, by decide⟩ else ⟨84, by decide⟩

private def repeatDelta (wide : Bool) : Addr := if wide then -20#64 else -16#64

def decremented (wide : Bool) (s : State) : State :=
  assign s .x9 (s.readReg64 .x9 - BitVec.ofNat 64 (transferBytes wide))

def copiedOnce (raw wide : Bool) (base : Addr) (s : State) : State :=
  (decremented wide (writtenTransfer wide s)).setPC (pcAt base (copyTop raw wide))

theorem oneCopyCycle {base : Addr} {s : State} (raw wide : Bool) (image : Loaded base s.mem)
    (running : s.status = .Running) (pc : s.pc = pcAt base (copyAt raw wide))
    (readable : s.mem.canRead (s.readReg64 .x12) (transferBytes wide) = true)
    (writable : s.mem.canWrite (s.readReg64 .x24) (transferBytes wide) = true)
    (apart : ∀ site : Site, ∀ lane < 4, ∀ offset < transferBytes wide,
      siteAt base site + BitVec.ofNat 64 lane ≠ s.readReg64 .x24 + BitVec.ofNat 64 offset) :
    LocalPath base 4 (Schedule.copyCycle base raw wide (s.readReg64 .x12) (s.readReg64 .x24))
      s (copiedOnce raw wide base s) ∧
      Loaded base (copiedOnce raw wide base s).mem := by
  have transferPC : s.pc = base +
      if raw then (if wide then 380#64 else 400#64) else if wide then 304#64 else 324#64 := by
    cases raw <;> cases wide <;> exact pc
  have transfer := transferOnce raw wide image running transferPC readable writable
  let written := writtenTransfer wide s
  let count := decremented wide written
  have afterWrite : Loaded base written.mem :=
    image.cells (transferPermissions wide s) (fun site lane known =>
      transferOutside wide s _ (apart site lane known))
  have nextPC : written.pc = siteAt base (subtractSite raw wide) := by
    change s.pc + 4#64 + 4#64 = _
    rw [pc]
    cases raw <;> cases wide <;>
      simp [pcAt, siteAt, copyAt, copyTop, subtractSite, BitVec.add_assoc]
  have branchPC : count.pc = siteAt base (repeatSite raw wide) := by
    change written.pc + 4#64 = _
    rw [nextPC]
    cases raw <;> cases wide <;> simp [pcAt, siteAt, subtractSite, repeatSite, BitVec.add_assoc]
  have size : (BitVec.ofNat 12 (transferBytes wide)).zeroExtend 64 = BitVec.ofNat 64 (transferBytes wide) := by
    cases wide <;> decide +kernel
  have reduction : (program base).evalInst
      (.addSubImm .W64 .SUB .x9 .x9 (BitVec.ofNat 12 (transferBytes wide)) false) written = count := by
    have result := subtract_word (written.readReg64 .x9) (BitVec.ofNat 64 (transferBytes wide))
    simp only [Program.evalInst, execInstWithSvc, execAddSubImm, evalAddSub, State.readReg, State.writeReg,
      Bool.false_eq_true, ite_false, ite_true, size, count, decremented, assign]
    rw [result]
  have decodedSub : decoded (subtractSite raw wide) =
      some (.addSubImm .W64 .SUB .x9 .x9 (BitVec.ofNat 12 (transferBytes wide)) false) := by
    cases raw <;> cases wide <;> decide +kernel
  have decodedRepeat : decoded (repeatSite raw wide) = some (.b (repeatDelta wide)) := by
    cases raw <;> cases wide <;> decide +kernel
  have third := LocalPath.one (subtractSite raw wide) nextPC decodedSub afterWrite running reduction
  have branch : (program base).evalInst (.b (repeatDelta wide)) count = copiedOnce raw wide base s := by
    change count.setPC (count.pc + repeatDelta wide) = count.setPC (pcAt base (copyTop raw wide))
    rw [branchPC]
    cases raw <;> cases wide <;> simp [pcAt, siteAt, repeatSite, repeatDelta, copyTop, BitVec.add_assoc]
  have fourth := LocalPath.one (repeatSite raw wide) branchPC decodedRepeat afterWrite running branch
  refine ⟨?_, afterWrite⟩
  cases raw <;> cases wide <;>
    simpa [Schedule.copyCycle, Schedule.control, Schedule.fetch, copyAt, copyTop, loadSite,
      instructionAccess, Snappy.UncompressBlock.ARM64.instructionAccess,
      nextPC, branchPC, siteAt, pcAt, subtractSite, repeatSite] using (transfer.append third).append fourth

end Snappy.FrameCompress.ARM64

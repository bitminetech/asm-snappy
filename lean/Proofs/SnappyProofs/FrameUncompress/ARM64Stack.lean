import SnappyProofs.FrameUncompress.ARM64Image
import SnappyProofs.GetUncompressedLength.ARM64Stack

namespace Snappy.FrameUncompress.ARM64

open Arm64 SnappyProofs.ARM64Memory
open Snappy.GetUncompressedLength.ARM64 (SaveSite saveSites savePair store_pair stackStores storeStack)

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

def frameBase (entry : State) : Addr := entry.sp - 144#64

def StackWritable (memory : Memory) (frame : Addr) : Prop :=
  ∀ offset : Nat, offset + 8 ≤ 144 → memory.canWrite (frame + BitVec.ofNat 64 offset) 8 = true

def StackCodeSeparate (code frame : Addr) : Prop :=
  ∀ site : Site, ∀ lane < 4, ∀ offset < 144,
    address code site + BitVec.ofNat 64 lane ≠ frame + BitVec.ofNat 64 offset

abbrev Row := Site × State

/-- The state at each wrapper instruction supplies its observed addresses. -/
inductive WrapperSteps (base : Addr) : List Row → State → State → Prop where
  | done (s : State) : WrapperSteps base [] s s
  | step {rows : List Row} {s mid final : State} (site : Site) (pc : s.pc = address base site)
      (loaded : Loaded base s.mem) (first : Step (program base) s mid) (tail : WrapperSteps base rows mid final) :
      WrapperSteps base ((site, s) :: rows) s final

theorem WrapperSteps.append {base : Addr} {a b : List Row} {s mid final : State}
    (first : WrapperSteps base a s mid) (tail : WrapperSteps base b mid final) :
    WrapperSteps base (a ++ b) s final := by
  induction first with
  | done => exact tail
  | step site pc loaded actual _ ih => exact .step site pc loaded actual (ih tail)

theorem WrapperSteps.actual {base : Addr} {rows : List Row} {s final : State}
    (steps : WrapperSteps base rows s final) : Steps (program base) s final := by
  induction steps with
  | done => exact .refl _
  | step _ _ _ first _ rest => exact .step first rest

theorem loadedOfCells {base : Addr} {old new : Memory} (image : Loaded base old)
    (permission : ∀ a, new.perm a = old.perm a)
    (unchanged : ∀ site : Site, ∀ lane < 4,
      new.cells (address base site + BitVec.ofNat 64 lane) = old.cells (address base site + BitVec.ofNat 64 lane)) :
    Loaded base new := by
  intro site
  obtain ⟨aligned, executable, word⟩ := image site
  exact ⟨aligned, allPerm_eq permission _ _ _ |>.trans executable,
    (read32_eq_of_cells new old _ (unchanged site)).trans word⟩

theorem loadedAfterStackWrite {base frame : Addr} {memory : Memory} (image : Loaded base memory)
    (apart : StackCodeSeparate base frame) (offset : Nat) (fits : offset + 8 ≤ 144) (value : Addr) :
    Loaded base (memory.write64 (frame + BitVec.ofNat 64 offset) value) := by
  let dest := frame + BitVec.ofNat 64 offset
  apply loadedOfCells image (fun a => write64_perm memory dest a value)
  intro site lane small
  apply write64_cells_outside
  intro i valid
  simpa only [dest, BitVec.add_assoc, ← BitVec.ofNat_add] using apart site lane small (offset + i) (by omega)

theorem loadedAfterPair {base frame : Addr} {s : State} (image : Loaded base s.mem)
    (apart : StackCodeSeparate base frame) (offset : Nat) (fits : offset + 16 ≤ 144) (first second : Reg) :
    Loaded base (savePair first second (frame + BitVec.ofNat 64 offset) s) := by
  unfold savePair
  have shifted : frame + BitVec.ofNat 64 offset + 8#64 = frame + BitVec.ofNat 64 (offset + 8) :=
    (BitVec.add_assoc frame (BitVec.ofNat 64 offset) 8#64).trans
      (congrArg (frame + ·) (BitVec.ofNat_add offset 8).symm)
  change Loaded base ((s.mem.write64 (frame + BitVec.ofNat 64 offset) (s.readReg64 first)).write64
    (frame + BitVec.ofNat 64 offset + 8#64) (s.readReg64 second))
  rw [shifted]
  exact loadedAfterStackWrite (loadedAfterStackWrite image apart offset (by omega) _) apart (offset + 8) (by omega) _

def reserved (s : State) : State :=
  ((s.setMem (savePair .x29 .lr (frameBase s) s)).writeReg64 .sp (frameBase s)).advancePC

def framed (s : State) : State := ((reserved s).writeReg64 .x29 (frameBase s)).advancePC

def prologue (s : State) : State :=
  saveSites.foldl (fun live slot => slot.save live) (framed s)

private theorem reserve {base : Addr} {s : State} (image : Loaded base s.mem) (running : s.status = .Running)
    (pc : s.pc = base) (aligned : s.spAligned = true) (writable : StackWritable s.mem (frameBase s)) :
    Step (program base) s (reserved s) := by
  have first := writable 0 (by decide)
  have second := writable 8 (by decide)
  simp only [frameBase, BitVec.sub_eq_add_neg, BitVec.add_zero] at first second
  change s.mem.canWrite (s.sp + 0xffffffffffffff70#64) 8 = true at first
  change s.mem.canWrite (s.sp + 0xffffffffffffff70#64 + 8#64) 8 = true at second
  have startPC : s.pc = address base ⟨0, by decide⟩ := by simpa [address] using pc
  have fetched := stepAt (instruction := .stp .W64 .x29 .lr (.PreIndex .sp (-144)))
    image running ⟨0, by decide⟩ startPC (by decide +kernel)
  simpa [Program.evalInst, execInstWithSvc, evalAddrMode, checkAddrSPAligned, checkRegSPAligned,
    AddrMode.baseReg, State.readReg64, Memory.writeSized, MemWidth.bytes, reserved,
    frameBase, savePair, BitVec.sub_eq_add_neg, aligned, first, second] using fetched

private theorem establishPointer (base : Addr) (s : State) :
    (program base).evalInst (.addSubImm .W64 .ADD .x29 .sp 0 false) s =
      (s.writeReg64 .x29 s.sp).advancePC := by
  simp [Program.evalInst, execInstWithSvc, execAddSubImm, evalAddSub, State.readReg,
    State.writeReg, State.readReg64, Snappy.FrameCompressSize.ARM64.model_add_result]

private theorem savedAt {base : Addr} {s : State} (site : Site) (slot : SaveSite)
    (fits : slot.offset + 16 ≤ 144) (image : Loaded base s.mem) (running : s.status = .Running)
    (pc : s.pc = address base site)
    (instruction : decoded site = some (.stp .W64 slot.first slot.second
      (.Offset .sp (BitVec.ofNat 64 slot.offset))))
    (apart : StackCodeSeparate base s.sp) (writable : StackWritable s.mem s.sp) (aligned : s.spAligned = true) :
    Step (program base) s (slot.save s) ∧ Loaded base (slot.save s).mem ∧
      StackWritable (slot.save s).mem s.sp := by
  have second : s.mem.canWrite (s.sp + BitVec.ofNat 64 slot.offset + 8#64) 8 = true := by
    simpa only [BitVec.add_assoc, ← BitVec.ofNat_add] using writable (slot.offset + 8) (by omega)
  have retires := stepAt image running site pc instruction
  rw [store_pair _ _ _ _ _ aligned (writable slot.offset (by omega)) second] at retires
  refine ⟨retires, loadedAfterPair image apart slot.offset fits slot.first slot.second, ?_⟩
  intro offset within
  simpa only [SaveSite.save, savePair, State.advancePC, State.setMem, write64_canWrite] using writable offset within

def saveRegisterRows (s : State) : List Row :=
  let first := (saveSites[0]'(by decide)).save s
  let second := (saveSites[1]'(by decide)).save first
  let third := (saveSites[2]'(by decide)).save second
  let fourth := (saveSites[3]'(by decide)).save third
  [(⟨2, by decide⟩, s), (⟨3, by decide⟩, first), (⟨4, by decide⟩, second),
    (⟨5, by decide⟩, third), (⟨6, by decide⟩, fourth)]

def prologueRows (s : State) : List Row :=
  (⟨0, by decide⟩, s) :: (⟨1, by decide⟩, reserved s) :: saveRegisterRows (framed s)

private theorem saveRegisters {base : Addr} {s : State}
    (image : Loaded base s.mem) (running : s.status = .Running) (pc : s.pc = base + 8#64)
    (aligned : s.spAligned = true) (apart : StackCodeSeparate base s.sp) (writable : StackWritable s.mem s.sp) :
    WrapperSteps base (saveRegisterRows s) s (saveSites.foldl (fun live slot => slot.save live) s) ∧
      Loaded base (saveSites.foldl (fun live slot => slot.save live) s).mem := by
  let p0 := saveSites[0]'(by decide)
  let p1 := saveSites[1]'(by decide)
  let p2 := saveSites[2]'(by decide)
  let p3 := saveSites[3]'(by decide)
  let p4 := saveSites[4]'(by decide)
  let s1 := p0.save s
  let s2 := p1.save s1
  let s3 := p2.save s2
  let s4 := p3.save s3
  have pc1 : s1.pc = base + 12#64 := by simp [s1, SaveSite.save, State.advancePC, State.setMem, pc, BitVec.add_assoc]
  have pc2 : s2.pc = base + 16#64 := by simp [s2, SaveSite.save, State.advancePC, State.setMem, pc1, BitVec.add_assoc]
  have pc3 : s3.pc = base + 20#64 := by simp [s3, SaveSite.save, State.advancePC, State.setMem, pc2, BitVec.add_assoc]
  have pc4 : s4.pc = base + 24#64 := by simp [s4, SaveSite.save, State.advancePC, State.setMem, pc3, BitVec.add_assoc]
  obtain ⟨first, image1, write1⟩ := savedAt ⟨2, by decide⟩ p0 (by decide) image running pc
    (by decide +kernel) apart writable aligned
  obtain ⟨second, image2, write2⟩ := savedAt ⟨3, by decide⟩ p1 (by decide) image1 running pc1
    (by decide +kernel) apart write1 aligned
  obtain ⟨third, image3, write3⟩ := savedAt ⟨4, by decide⟩ p2 (by decide) image2 running pc2
    (by decide +kernel) apart write2 aligned
  obtain ⟨fourth, image4, write4⟩ := savedAt ⟨5, by decide⟩ p3 (by decide) image3 running pc3
    (by decide +kernel) apart write3 aligned
  obtain ⟨fifth, image5, _⟩ := savedAt ⟨6, by decide⟩ p4 (by decide) image4 running pc4
    (by decide +kernel) apart write4 aligned
  exact ⟨.step ⟨2, by decide⟩ pc image first (.step ⟨3, by decide⟩ pc1 image1 second
    (.step ⟨4, by decide⟩ pc2 image2 third (.step ⟨5, by decide⟩ pc3 image3 fourth
      (.step ⟨6, by decide⟩ pc4 image4 fifth (.done _))))), image5⟩

theorem enterFrameRows {base : Addr} {s : State} (image : Loaded base s.mem) (running : s.status = .Running)
    (pc : s.pc = base) (aligned : s.spAligned = true) (frameAligned : (frameBase s &&& 15#64) = 0#64)
    (apart : StackCodeSeparate base (frameBase s)) (writable : StackWritable s.mem (frameBase s)) :
    WrapperSteps base (prologueRows s) s (prologue s) ∧ Loaded base (prologue s).mem := by
  have first := reserve image running pc aligned writable
  have frameImage : Loaded base (reserved s).mem := by
    simpa only [reserved, State.advancePC, State.writeReg64, State.setMem, BitVec.add_zero] using
      loadedAfterPair image apart 0 (by decide) .x29 .lr
  have nextPC : (reserved s).pc = base + 4#64 := by
    simp [reserved, State.advancePC, State.writeReg64, State.setMem, pc]
  have second := stepAt (instruction := .addSubImm .W64 .ADD .x29 .sp 0 false)
    frameImage running ⟨1, by decide⟩ nextPC (by decide +kernel)
  rw [establishPointer] at second
  have savePC : (framed s).pc = base + 8#64 := by
    simp [framed, State.advancePC, State.writeReg64, nextPC, BitVec.add_assoc]
  have stillWritable : StackWritable (framed s).mem (framed s).sp := by
    intro offset size
    simpa only [framed, reserved, savePair, State.advancePC, State.writeReg64, State.setMem, write64_canWrite]
      using writable offset size
  have stillAligned : (framed s).spAligned = true := by
    simp [State.spAligned, framed, reserved, State.advancePC, State.writeReg64, frameAligned]
  obtain ⟨saves, loaded⟩ := saveRegisters (s := framed s) frameImage running savePC
    stillAligned apart stillWritable
  have startPC : s.pc = address base ⟨0, by decide⟩ := by simpa [address] using pc
  exact ⟨.step ⟨0, by decide⟩ startPC image first (.step ⟨1, by decide⟩ nextPC frameImage second saves), loaded⟩

theorem enterFrame {base : Addr} {s : State} (image : Loaded base s.mem) (running : s.status = .Running)
    (pc : s.pc = base) (aligned : s.spAligned = true) (frameAligned : (frameBase s &&& 15#64) = 0#64)
    (apart : StackCodeSeparate base (frameBase s)) (writable : StackWritable s.mem (frameBase s)) :
    ∃ rows, WrapperSteps base rows s (prologue s) ∧ rows.length = 7 ∧ Loaded base (prologue s).mem := by
  obtain ⟨started, loaded⟩ := enterFrameRows image running pc aligned frameAligned apart writable
  exact ⟨_, started, rfl, loaded⟩

theorem prologue_memory (s : State) :
    (prologue s).mem = storeStack (frameBase s) s.mem (stackStores s) := by
  simp [prologue, framed, reserved, saveSites, SaveSite.save, savePair, storeStack, stackStores,
    Snappy.GetUncompressedLength.ARM64.stackRegisters, State.setMem, State.advancePC, State.writeReg64,
    State.readReg64, RegFile.read, RegFile.write, BitVec.add_assoc]

end Snappy.FrameUncompress.ARM64

import SnappyProofs.FrameUncompress.ARM64LoopEntry

namespace Snappy.FrameUncompress.ARM64

open Arm64 SnappyProofs.ARM64Memory
open Snappy.GetUncompressedLength.ARM64 (savePair)

set_option maxRecDepth 20000
set_option maxHeartbeats 4500000

def WordOutsideImage (code dest : Addr) : Prop :=
  ∀ site : Site, ∀ lane < 4, ∀ i < 8,
    address code site + BitVec.ofNat 64 lane ≠ dest + BitVec.ofNat 64 i

private theorem loadedAfterWord {code dest value : Addr} {m : Memory} (image : Loaded code m)
    (apart : WordOutsideImage code dest) :
    Loaded code (m.write64 dest value) := by
  apply loadedOfCells image (fun a => write64_perm m dest a value)
  intro site lane known
  exact write64_cells_outside m dest _ value (apart site lane known)

structure PublishGrants (code : Addr) (s : State) : Prop where
  consumed : s.mem.canWrite (s.readReg64 .x23) 8 = true
  offset : s.mem.canWrite (s.readReg64 .x22 + 8#64) 8 = true
  count : s.mem.canWrite (s.readReg64 .x22 + 16#64) 8 = true
  consumedSeparate : WordOutsideImage code (s.readReg64 .x23)
  offsetSeparate : WordOutsideImage code (s.readReg64 .x22 + 8#64)
  countSeparate : WordOutsideImage code (s.readReg64 .x22 + 16#64)

def consumedStored (s : State) : State :=
  (s.setMem (s.mem.write64 (s.readReg64 .x23) (s.readReg64 .x24))).advancePC

def offsetReady (s : State) : State := (s.writeReg64 .x9 24).advancePC

def descriptorStored (s : State) : State :=
  (s.setMem (savePair .x9 .x21 (s.readReg64 .x22 + 8#64) s)).advancePC

def published (base : Addr) (s : State) : State :=
  ((descriptorStored (offsetReady (consumedStored s))).writeReg64 .x0 0).setPC (base + 548#64)

private theorem storeConsumedWord (base : Addr) (s : State) (granted : s.mem.canWrite (s.readReg64 .x23) 8 = true) :
    (program base).evalInst (.str .X64 .x24 (.Offset .x23 0)) s = consumedStored s := by
  have writeAt : s.mem.canWrite (s.regs.regs 23#5) 8 = true := granted
  simp [Program.evalInst, execInstWithSvc, evalAddrMode, checkAddrSPAligned, checkRegSPAligned,
    AddrMode.baseReg, State.readReg64, Memory.writeSized, MemWidth.bytes, RegFile.read,
    State.setMem, State.advancePC, consumedStored, writeAt]

private theorem storeDescriptor (base : Addr) (s : State)
    (first : s.mem.canWrite (s.readReg64 .x22 + 8#64) 8 = true)
    (second : s.mem.canWrite (s.readReg64 .x22 + 16#64) 8 = true) :
    (program base).evalInst (.stp .W64 .x9 .x21 (.Offset .x22 8)) s = descriptorStored s := by
  have offsetAt : s.mem.canWrite (s.regs.regs 22#5 + 8#64) 8 = true := first
  have countAt : s.mem.canWrite (s.regs.regs 22#5 + 16#64) 8 = true := second
  simp [Program.evalInst, execInstWithSvc, evalAddrMode, checkAddrSPAligned, checkRegSPAligned,
    AddrMode.baseReg, State.readReg64, Memory.writeSized, MemWidth.bytes, RegFile.read,
    State.setMem, State.advancePC, descriptorStored, savePair, offsetAt, countAt, BitVec.add_assoc]

def publicationRows (s : State) : List Row :=
  let a := consumedStored s
  let b := offsetReady a
  let c := descriptorStored b
  let d := (c.writeReg64 .x0 0).advancePC
  [(⟨117, by decide⟩, s), (⟨118, by decide⟩, a), (⟨119, by decide⟩, b), (⟨120, by decide⟩, c), (⟨121, by decide⟩, d)]

theorem publishResult {base : Addr} {s : State} (image : Loaded base s.mem) (running : s.status = .Running)
    (pc : s.pc = base + 468#64) (grants : PublishGrants base s) :
    WrapperSteps base (publicationRows s) s (published base s) ∧ Loaded base (published base s).mem := by
  let a := consumedStored s
  let b := offsetReady a
  let c := descriptorStored b
  let d := (c.writeReg64 .x0 0).advancePC
  have pcA : a.pc = base + 472#64 := by simp [a, consumedStored, State.setMem, State.advancePC, pc, BitVec.add_assoc]
  have pcB : b.pc = base + 476#64 := by simp [b, offsetReady, State.writeReg64, State.advancePC, pcA, BitVec.add_assoc]
  have pcC : c.pc = base + 480#64 := by simp [c, descriptorStored, State.setMem, State.advancePC, pcB, BitVec.add_assoc]
  have pcD : d.pc = base + 484#64 := by simp [d, State.writeReg64, State.advancePC, pcC, BitVec.add_assoc]
  have imageA : Loaded base a.mem := loadedAfterWord image grants.consumedSeparate
  have bOutput : b.readReg64 .x22 = s.readReg64 .x22 := by
    simp [b, offsetReady, a, consumedStored, State.readReg64, State.writeReg64, RegFile.read, RegFile.write,
      State.setMem, State.advancePC]
  have firstWord : b.mem.canWrite (b.readReg64 .x22 + 8#64) 8 = true := by
    rw [bOutput]
    simpa only [b, a, offsetReady, consumedStored, State.setMem, State.advancePC, State.writeReg64, write64_canWrite]
      using grants.offset
  have secondWord : b.mem.canWrite (b.readReg64 .x22 + 16#64) 8 = true := by
    rw [bOutput]
    simpa only [b, a, offsetReady, consumedStored, State.setMem, State.advancePC, State.writeReg64, write64_canWrite]
      using grants.count
  have offset : WordOutsideImage base (b.readReg64 .x22 + 8#64) := bOutput.symm ▸ grants.offsetSeparate
  have count : WordOutsideImage base (b.readReg64 .x22 + 8#64 + 8#64) := by
    simpa only [bOutput, BitVec.add_assoc, show 8#64 + 8#64 = 16#64 from rfl] using grants.countSeparate
  have imageC : Loaded base c.mem := loadedAfterWord (loadedAfterWord imageA offset) count
  have first := WrapperSteps.one (s := s) ⟨117, by decide⟩ pc (by decide +kernel) image running
    (storeConsumedWord base s grants.consumed)
  have second := WrapperSteps.one (s := a) ⟨118, by decide⟩ pcA (by decide +kernel) imageA running
    (moveImmediate base a .x9 24)
  have third := WrapperSteps.one (s := b) ⟨119, by decide⟩ pcB (by decide +kernel) imageA running
    (storeDescriptor base b firstWord secondWord)
  have fourth := WrapperSteps.one (s := c) ⟨120, by decide⟩ pcC (by decide +kernel) imageC running
    (moveImmediate base c .x0 0)
  have exit : (program base).evalInst (.b 64) d = published base s := by
    change d.setPC (d.pc + 64#64) = d.setPC (base + 548#64)
    rw [pcD, BitVec.add_assoc] <;> rfl
  have fifth := WrapperSteps.one (s := d) ⟨121, by decide⟩ pcD (by decide +kernel) imageC running exit
  exact ⟨first.append (second.append (third.append (fourth.append fifth))), imageC⟩

end Snappy.FrameUncompress.ARM64

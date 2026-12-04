import SnappyProofs.FrameUncompress.ARM64LoopEntry
import SnappyProofs.FrameUncompress.ARM64Header

namespace Snappy.FrameUncompress.ARM64

open Arm64

set_option maxRecDepth 20000
set_option maxHeartbeats 3500000

def addChunkBody (s : State) : State :=
  (s.writeReg64 .x24 (s.readReg64 .x24 + s.readReg64 .x28)).advancePC

def addChunkHeader (s : State) : State :=
  (s.writeReg64 .x24 (s.readReg64 .x24 + 4#64)).advancePC

def moreChunks (s : State) : State := (s.writeReg64 .x26 0).advancePC

def advanced (base : Addr) (s : State) : State :=
  (moreChunks (addChunkHeader (addChunkBody s))).setPC (base + 88#64)

def advanceRows (s : State) : List Row :=
  let a := addChunkBody s
  let b := addChunkHeader a
  let c := moreChunks b
  [(⟨113, by decide⟩, s), (⟨114, by decide⟩, a), (⟨115, by decide⟩, b), (⟨116, by decide⟩, c)]

theorem proceedChunk {base : Addr} {s : State} (image : Loaded base s.mem) (running : s.status = .Running)
    (pc : s.pc = base + 452#64) :
    WrapperSteps base (advanceRows s) s (advanced base s) := by
  let a := addChunkBody s
  let b := addChunkHeader a
  let c := moreChunks b
  have pcA : a.pc = base + 456#64 := by simp [a, addChunkBody, State.advancePC, State.writeReg64, pc, BitVec.add_assoc]
  have pcB : b.pc = base + 460#64 := by simp [b, addChunkHeader, State.advancePC, State.writeReg64, pcA, BitVec.add_assoc]
  have pcC : c.pc = base + 464#64 := by simp [c, moreChunks, State.advancePC, State.writeReg64, pcB, BitVec.add_assoc]
  have first := WrapperSteps.one (s := s) ⟨113, by decide⟩ pc (by decide +kernel) image running
    (addRegister base s .x24 .x24 .x28)
  have second := WrapperSteps.one (s := a) ⟨114, by decide⟩ pcA (by decide +kernel) image running
    (addImmediate base a .x24 .x24 4)
  have third := WrapperSteps.one (s := b) ⟨115, by decide⟩ pcB (by decide +kernel) image running
    (moveImmediate base b .x26 0)
  have loop : (program base).evalInst (.b (-376)) c = advanced base s := by
    change c.setPC (c.pc + (-376 : Addr)) = c.setPC (base + 88#64)
    rw [pcC, BitVec.add_assoc] <;> rfl
  have fourth := WrapperSteps.one (s := c) ⟨116, by decide⟩ pcC (by decide +kernel) image running loop
  exact first.append (second.append (third.append fourth))

theorem advancedProgress {base : Addr} {s : State}
    (within : (s.readReg64 .x24).toNat + 4 + (s.readReg64 .x28).toNat < 2 ^ 64) :
    ((advanced base s).readReg64 .x24).toNat = (s.readReg64 .x24).toNat + 4 + (s.readReg64 .x28).toNat ∧
      (advanced base s).readReg64 .x26 = 0#64 ∧ (advanced base s).mem = s.mem := by
  let next := advanced base s
  have cursor : next.readReg64 .x24 = s.readReg64 .x24 + s.readReg64 .x28 + 4#64 := by
    simp [next, advanced, moreChunks, addChunkHeader, addChunkBody, State.setPC, State.advancePC, State.writeReg64,
      State.readReg64, RegFile.read, RegFile.write]
  refine ⟨?_, ?_, rfl⟩
  · change (next.readReg64 .x24).toNat = _
    rw [cursor, advanceChunk _ _ within]
  · simp [advanced, moreChunks, addChunkHeader, addChunkBody, State.setPC, State.advancePC, State.writeReg64,
      State.readReg64, RegFile.read, RegFile.write]

end Snappy.FrameUncompress.ARM64

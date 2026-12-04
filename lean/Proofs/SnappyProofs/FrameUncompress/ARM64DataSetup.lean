import SnappyProofs.FrameUncompress.ARM64ChunkBounds

namespace Snappy.FrameUncompress.ARM64

open Arm64

set_option maxRecDepth 20000
set_option maxHeartbeats 4500000

def checksumRoom (base : Addr) (s : State) : State :=
  (subtractFlags s .xzr .x28 4#64).setPC
    (base + if (s.readReg64 .x28).toNat < 4 then 520#64 else 192#64)

theorem checkChecksumRoom {base : Addr} {s : State} (image : Loaded base s.mem) (running : s.status = .Running)
    (pc : s.pc = base + 184#64) :
    ∃ rows, WrapperSteps base rows s (checksumRoom base s) ∧ rows.length = 2 ∧
      rows.map (fun row => row.1.val) = [46, 47] := by
  let compared := subtractFlags s .xzr .x28 4#64
  have nextPC : compared.pc = base + 188#64 := by
    simp [compared, subtractFlags, State.advancePC, State.writeReg64, State.setPState, pc, BitVec.add_assoc]
  have first := WrapperSteps.one (s := s) ⟨46, by decide⟩ pc (by decide +kernel) image running
    (subtractImmediate base s .xzr .x28 4)
  have action : (program base).evalInst (.bCond .CC 332) compared = checksumRoom base s := by
    have branch := branchBelow base s .xzr .x28 4#64 332
    change (program base).evalInst (.bCond .CC 332) compared = compared.setPC
      (compared.pc + if (s.readReg64 .x28).toNat < 4 then 332#64 else 4#64) at branch
    rw [branch, nextPC]
    by_cases enough : (s.readReg64 .x28).toNat < 4 <;> simp [checksumRoom, compared, enough, BitVec.add_assoc]
  have second := WrapperSteps.one (s := compared) ⟨47, by decide⟩ nextPC (by decide +kernel) image running action
  exact ⟨_, first.append second, rfl, rfl⟩

def checksumLoaded (s : State) : State :=
  let next := s.writeReg64 .x12 (s.readReg64 .x12 + 4#64)
  (next.writeReg64 .x13 ((s.mem.read32 (s.readReg64 .x12)).zeroExtend 64)).advancePC

def checksumSaved (s : State) : State :=
  (s.setMem (s.mem.write64 (s.sp + 128#64) (s.readReg64 .x13))).advancePC

def availablePayload (s : State) : State :=
  (s.writeReg64 .x14 (s.readReg64 .x28 - 4#64)).advancePC

def remainingOutput (s : State) : State :=
  (s.writeReg64 .x15 (s.readReg64 .x21 - s.readReg64 .x25)).advancePC

def dataPrepared (base : Addr) (s : State) : State :=
  let ready := remainingOutput (availablePayload (checksumSaved (checksumLoaded s)))
  ready.setPC (base + if s.readReg32 .x10 = 0#32 then 284#64 else 212#64)

private theorem loadChecksum (base : Addr) (s : State) (readable : s.mem.canRead (s.readReg64 .x12) 4 = true) :
    (program base).evalInst (.ldr .W32 .W32 false .x13 (.PostIndex .x12 4)) s = checksumLoaded s := by
  have input : s.mem.canRead (s.regs.regs 12#5) 4 = true := readable
  simp [Program.evalInst, execInstWithSvc, evalAddrMode, checkAddrSPAligned, checkRegSPAligned,
    AddrMode.baseReg, State.readReg64, State.writeReg, State.writeReg64, State.advancePC,
    Memory.readSized, MemWidth.bytes, RegFile.read, RegFile.write, checksumLoaded, input]

private theorem saveChecksum (base : Addr) (s : State) (aligned : s.spAligned = true)
    (writable : s.mem.canWrite (s.sp + 128#64) 8 = true) :
    (program base).evalInst (.str .X64 .x13 (.Offset .sp 128)) s = checksumSaved s := by
  simp [Program.evalInst, execInstWithSvc, evalAddrMode, checkAddrSPAligned, checkRegSPAligned,
    AddrMode.baseReg, State.readReg64, Memory.writeSized, MemWidth.bytes, State.setMem,
    State.advancePC, checksumSaved, aligned, writable]

def prepareDataRows (s : State) : List Row :=
  let a := checksumLoaded s
  let b := checksumSaved a
  let c := availablePayload b
  let d := remainingOutput c
  [(⟨48, by decide⟩, s), (⟨49, by decide⟩, a), (⟨50, by decide⟩, b), (⟨51, by decide⟩, c), (⟨52, by decide⟩, d)]

/-- Read the checksum after its size guard, save its full zero-extended word,
and select the compressed or uncompressed data path. -/
theorem prepareData {base : Addr} {s : State} (image : Loaded base s.mem) (running : s.status = .Running)
    (pc : s.pc = base + 192#64) (readable : s.mem.canRead (s.readReg64 .x12) 4 = true)
    (aligned : s.spAligned = true) (writable : s.mem.canWrite (s.sp + 128#64) 8 = true)
    (separate : StackCodeSeparate base s.sp) :
    WrapperSteps base (prepareDataRows s) s (dataPrepared base s) ∧
      Loaded base (dataPrepared base s).mem := by
  let a := checksumLoaded s
  let b := checksumSaved a
  let c := availablePayload b
  let d := remainingOutput c
  have pcA : a.pc = base + 196#64 := by
    simp [a, checksumLoaded, State.writeReg64, State.advancePC, pc, BitVec.add_assoc]
  have pcB : b.pc = base + 200#64 := by
    simp [b, checksumSaved, State.setMem, State.advancePC, pcA, BitVec.add_assoc]
  have pcC : c.pc = base + 204#64 := by
    simp [c, availablePayload, State.writeReg64, State.advancePC, pcB, BitVec.add_assoc]
  have pcD : d.pc = base + 208#64 := by
    simp [d, remainingOutput, State.writeReg64, State.advancePC, pcC, BitVec.add_assoc]
  have first := WrapperSteps.one (s := s) ⟨48, by decide⟩ pc (by decide +kernel) image running
    (loadChecksum base s readable)
  have second := WrapperSteps.one (s := a) ⟨49, by decide⟩ pcA (by decide +kernel) image running
    (saveChecksum base a aligned writable)
  have withChecksum : Loaded base b.mem := loadedAfterStackWrite image separate 128 (by decide) _
  have third := WrapperSteps.one (s := b) ⟨50, by decide⟩ pcB (by decide +kernel) withChecksum running
    (subtractConstant base b .x14 .x28 4)
  have fourth := WrapperSteps.one (s := c) ⟨51, by decide⟩ pcC (by decide +kernel) withChecksum running
    (subtractRegister base c .x15 .x21 .x25)
  have sameTag : d.readReg32 .x10 = s.readReg32 .x10 := by
    simp [d, c, b, a, remainingOutput, availablePayload, checksumSaved, checksumLoaded,
      State.advancePC, State.setMem, State.writeReg64, State.readReg32, State.readReg64, RegFile.read, RegFile.write]
  have choose : (program base).evalInst (.cbz .W32 false .x10 76) d = dataPrepared base s := by
    change (program base).evalInst (.cbz .W32 false .x10 76) d =
      d.setPC (base + if s.readReg32 .x10 = 0#32 then 284#64 else 212#64)
    have isZero : (s.readReg32 .x10).setWidth 64 = 0#64 ↔ s.readReg32 .x10 = 0#32 := by
      constructor
      · intro zero
        apply BitVec.eq_of_toNat_eq
        have word := congrArg BitVec.toNat zero
        rw [BitVec.toNat_setWidth_of_le (by decide : 32 ≤ 64)] at word
        change (s.readReg32 .x10).toNat = 0 at word ⊢
        exact word
      · intro zero
        rw [zero]
        rfl
    by_cases compressed : s.readReg32 .x10 = 0#32 <;>
      simp [Program.evalInst, execInstWithSvc, State.readReg, State.advancePC, State.setPC,
        sameTag, pcD, isZero, compressed, BitVec.add_assoc]
  have fifth := WrapperSteps.one (s := d) ⟨52, by decide⟩ pcD (by decide +kernel) withChecksum running choose
  exact ⟨first.append (second.append (third.append (fourth.append fifth))), withChecksum⟩

end Snappy.FrameUncompress.ARM64

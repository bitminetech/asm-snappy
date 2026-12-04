import SnappyProofs.FrameUncompress.ARM64DataGuards
import SnappyProofs.Crc32c.ARM64Expected

namespace Snappy.FrameUncompress.ARM64

open Arm64

set_option maxRecDepth 20000
set_option maxHeartbeats 4500000

def checksumInputArg (s : State) : State :=
  (s.writeReg64 .x0 (s.sp + 112#64)).advancePC

def checksumResultArg (s : State) : State :=
  (s.writeReg64 .x1 (s.sp + 96#64)).advancePC

def checksumState (base : Addr) (s : State) : State :=
  let ready := checksumResultArg (checksumInputArg s)
  (ready.writeReg64 .lr (base + 380#64)).setPC (crcBase base)

def checksumEntryRows (s : State) : List Row :=
  [(⟨92, by decide⟩, s), (⟨93, by decide⟩, checksumInputArg s),
    (⟨94, by decide⟩, checksumResultArg (checksumInputArg s))]

theorem enterChecksum {base : Addr} {s : State} (image : Loaded base s.mem) (running : s.status = .Running)
    (pc : s.pc = base + 368#64) :
    WrapperSteps base (checksumEntryRows s) s (checksumState base s) := by
  let a := checksumInputArg s
  let b := checksumResultArg a
  have pcA : a.pc = base + 372#64 := by simp [a, checksumInputArg, State.advancePC, State.writeReg64, pc, BitVec.add_assoc]
  have pcB : b.pc = base + 376#64 := by simp [b, checksumResultArg, State.advancePC, State.writeReg64, pcA, BitVec.add_assoc]
  have first := WrapperSteps.one (s := s) ⟨92, by decide⟩ pc (by decide +kernel) image running
    (addImmediate base s .x0 .sp 112)
  have second := WrapperSteps.one (s := a) ⟨93, by decide⟩ pcA (by decide +kernel) image running
    (addImmediate base a .x1 .sp 96)
  have third : WrapperSteps base [(⟨94, by decide⟩, b)] b (checksumState base s) :=
    .step ⟨94, by decide⟩ pcB image (callChecksum image running pcB) (.done _)
  exact first.append (second.append third)

theorem checksumArguments (base : Addr) (s : State) :
    (checksumState base s).readReg64 .x0 = s.sp + 112#64 ∧
      (checksumState base s).readReg64 .x1 = s.sp + 96#64 ∧
      (checksumState base s).readReg64 .lr = base + 380#64 ∧
      (checksumState base s).sp = s.sp ∧ (checksumState base s).mem = s.mem := by
  simp [checksumState, checksumInputArg, checksumResultArg, State.advancePC, State.writeReg64,
    State.setPC, State.readReg64, RegFile.read, RegFile.write]

/-- Supply the decoded chunk as the initialized span consumed by the linked
checksum routine. -/
theorem checksumEntry {base : Addr} {s : State} {chunk : ByteArray}
    (running : s.status = .Running)
    (image : Snappy.Crc32c.ARM64.ImageLoaded (crcBase base) s.mem)
    (span : s.mem.canRead (s.sp + 112#64) 8 = true) (count : s.mem.canRead (s.sp + 120#64) 8 = true)
    (length : (s.mem.read64 (s.sp + 120#64)).toNat = chunk.size)
    (extent : (s.mem.read64 (s.sp + 112#64)).toNat + chunk.size < 2 ^ 64)
    (payload : Snappy.Crc32c.ARM64.Payload s.mem (s.mem.read64 (s.sp + 112#64)) chunk.data.toList)
    (writable : s.mem.canWrite (s.sp + 96#64) 8 = true)
    (codeApart : Snappy.Crc32c.ARM64.CodeOutputDisjoint (crcBase base) (s.sp + 96#64))
    (tableApart : Snappy.Crc32c.ARM64.TableOutputDisjoint (crcBase base) (s.sp + 96#64)) :
    Snappy.Crc32c.ARM64.CallInput (checksumState base s) chunk := by
  let next := checksumState base s
  obtain ⟨inputArg, outputArg, _, _, mem⟩ := checksumArguments base s
  have desc : Snappy.Crc32c.ARM64.descriptor next = s.sp + 112#64 := inputArg
  have out : Snappy.Crc32c.ARM64.output next = s.sp + 96#64 := outputArg
  have second : Snappy.Crc32c.ARM64.descriptor next + 8#64 = s.sp + 120#64 := by
    rw [desc, BitVec.add_assoc]
    rfl
  have src : Snappy.Crc32c.ARM64.cursor next = s.mem.read64 (s.sp + 112#64) := by
    change next.mem.read64 (Snappy.Crc32c.ARM64.descriptor next) = _
    rw [desc]
    exact congrArg (fun m => m.read64 (s.sp + 112#64)) mem
  have words : next.mem.read64 (Snappy.Crc32c.ARM64.descriptor next + 8#64) =
      s.mem.read64 (s.sp + 120#64) := by
    rw [second]
    exact congrArg (fun m => m.read64 (s.sp + 120#64)) mem
  have firstRead : next.mem.canRead (Snappy.Crc32c.ARM64.descriptor next) 8 = true := by
    rw [desc]
    exact (congrArg (fun m => m.canRead (s.sp + 112#64) 8) mem).trans span
  have secondRead : next.mem.canRead (Snappy.Crc32c.ARM64.descriptor next + 8#64) 8 = true := by
    rw [second]
    exact (congrArg (fun m => m.canRead (s.sp + 120#64) 8) mem).trans count
  have countExact : chunk.size = (Snappy.Crc32c.ARM64.count next).toNat :=
    length.symm.trans (congrArg BitVec.toNat words).symm
  have room : (Snappy.Crc32c.ARM64.cursor next).toNat + chunk.size < 2 ^ 64 := by
    rw [src]
    exact extent
  have bytes : Snappy.Crc32c.ARM64.Payload next.mem (Snappy.Crc32c.ARM64.cursor next) chunk.data.toList := by
    rw [src]
    exact mem.symm ▸ payload
  have canWrite : next.mem.canWrite (Snappy.Crc32c.ARM64.output next) 8 = true := by
    rw [out]
    exact (congrArg (fun m => m.canWrite (s.sp + 96#64) 8) mem).trans writable
  exact ⟨image, running, firstRead, secondRead, countExact, room, bytes, canWrite,
    out.symm ▸ codeApart, out.symm ▸ tableApart⟩

end Snappy.FrameUncompress.ARM64

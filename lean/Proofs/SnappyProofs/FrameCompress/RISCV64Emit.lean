import SnappyProofs.FrameCompress.RISCV64PacketAdvance
import SnappyProofs.FrameCompress.RISCV64PacketHeader
import SnappyProofs.FrameCompress.RISCV64GateMemory

noncomputable section

set_option maxRecDepth 18000
set_option maxHeartbeats 4000000

namespace Snappy.FrameCompress.RISCV64
open LeanRV64D SnappyProofs.RISCV64Scalar SnappyProofs.ARM64Memory
open Snappy.Compress.RISCV64
open Snappy.ReadLength.RISCV64 (Event Region separatedPoint)

theorem packetHeaderMemOutside (memory : Memory) (kind : CopyKind) (target sum a : Addr) (count : Nat)
    (apart : ∀ i < 8, a ≠ target + BitVec.ofNat 64 i) :
    (packetHeaderMem memory kind target sum count).cells a = memory.cells a := by
  have rest (i : Nat) (bound : i < 4) : a ≠ target + 4#64 + BitVec.ofNat 64 i := by
    rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat]
    exact apart (4 + i) (by omega)
  have h0 : a ≠ target := by simpa using apart 0 (by decide)
  have h1 : a ≠ target + 1#64 := apart 1 (by decide)
  have h2 : a ≠ target + 2#64 := apart 2 (by decide)
  have h3 : a ≠ target + 3#64 := apart 3 (by decide)
  have h4 : a ≠ target + 4#64 := by simpa using rest 0 (by decide)
  have h5 : a ≠ target + 4#64 + 1#64 := rest 1 (by decide)
  have h6 : a ≠ target + 4#64 + 2#64 := rest 2 (by decide)
  have h7 : a ≠ target + 4#64 + 3#64 := rest 3 (by decide)
  simp [packetHeaderMem, packetWordMemory, Arm64.Memory.write8, h0,h1,h2,h3,h4,h5,h6,h7]

def packetMem (memory : Memory) (kind : CopyKind) (target sum : Addr) (bytes : List UInt8) : Memory :=
  copyMem (packetHeaderMem memory kind target sum bytes.length) (target + 8#64) bytes

def packetTrace (p : Placement) (kind : CopyKind) (source target : Addr) (count : Nat) : List Event :=
  packetHeaderTrace p kind target ++ copyTrace p kind source (target + 8#64) count ++ packetAdvanceTrace p kind

structure PacketInput (s : Invocation) (cur : Cursor s) (kind : CopyKind) (position cursor width : Nat)
    (source sum : Addr) (bytes : List UInt8) : Prop where
  pc : cur.cpu.pc = s.place.code + BitVec.ofNat 64 kind.prepareAt
  layout : LoopRegisters s.place cur.cpu position cursor
  checksum : cur.cpu.reg 29 = sum
  widthReg : cur.cpu.reg 23 = BitVec.ofNat 64 width
  countReg : cur.cpu.reg kind.countReg = BitVec.ofNat 64 bytes.length
  sourceReg : kind.sourceReg cur.cpu = source
  countSafe : bytes.length < 2^64
  read : ∀ i < bytes.length, Readable s.place (source + BitVec.ofNat 64 i) 1
  write : ∀ i < 8 + bytes.length, Writable s.place ((s.place.output.base + BitVec.ofNat 64 cursor) + BitVec.ofNat 64 i) 1
  separate : ∀ i < bytes.length, ∀ j < 8 + bytes.length,
    source + BitVec.ofNat 64 i ≠ (s.place.output.base + BitVec.ofNat 64 cursor) + BitVec.ofNat 64 j
  snapshot : ∀ i b, bytes[i]? = some b → cur.memory.read8 (source + BitVec.ofNat 64 i) = b.toBitVec

theorem emit_packet {s : Invocation} (entry : Entry rawImage s) (kind : CopyKind)
    {cur : Cursor s} {position cursor width : Nat} {source sum : Addr} {bytes : List UInt8}
    (ready : PacketInput s cur kind position cursor width source sum bytes) :
    ∃ after : Cursor s,
      Path s.place.code (packetTrace s.place kind source (s.place.output.base + BitVec.ofNat 64 cursor) bytes.length)
        cur.machine after.machine ∧ (after.cpu.pc = s.place.code + 128#64) ∧
      LoopRegisters s.place after.cpu (position + width) (cursor + 8 + bytes.length) ∧
      FixedRegs cur.cpu after.cpu ∧ after.memory = packetMem cur.memory kind (s.place.output.base + BitVec.ofNat 64 cursor) sum bytes := by
  let target := s.place.output.base + BitVec.ofNat 64 cursor
  obtain ⟨head, header, headState⟩ := prepare_packet_header entry kind cur ready.pc ready.layout.cursor ready.checksum
    ready.countReg ready.sourceReg (fun i h => ready.write i (by omega))
  have bump (i : Nat) : target + 8#64 + BitVec.ofNat 64 i = target + BitVec.ofNat 64 (8 + i) := by
    rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat]
  have copies : CopyReady s.place head.cpu head.memory kind source (target + 8#64) bytes := by
    refine ⟨headState.pc, headState.source, headState.cursor, headState.lengthReg, ready.countSafe, ?_, ready.read, ?_, ?_⟩
    · intro i inside j other
      rw [bump]
      exact ready.separate i inside (8 + j) (by omega)
    · intro i inside
      rw [bump]
      exact ready.write (8 + i) (by omega)
    · intro i b found
      rw [headState.memory]
      have inside := (List.getElem?_eq_some_iff.mp found).1
      have cells := packetHeaderMemOutside cur.memory kind target sum (source + BitVec.ofNat 64 i)
        bytes.length (fun j small => ready.separate i inside j (by omega))
      have read := ready.snapshot i b found
      unfold Arm64.Memory.read8 at read ⊢
      rw [cells]
      exact read
  obtain ⟨copied, copyPath, done⟩ := copy_loop entry kind copies
  have keeps (r : Reg) (r5 : r ≠ 5#5 := by decide) (r6 : r ≠ 6#5 := by decide) (r7 : r ≠ 7#5 := by decide)
      (r22 : r ≠ 22#5 := by decide) (r30 : r ≠ 30#5 := by decide) : copied.cpu.reg r = cur.cpu.reg r :=
    (done.kept r r6 r7 r22 r30).trans (headState.registers r r5 r6 r7 r22 r30)
  have afterCopy : LoopRegisters s.place copied.cpu position (cursor + 8 + bytes.length) := by
    refine ⟨⟨(keeps 2).trans ready.layout.general.stack, (keeps 9).trans ready.layout.general.payload,
      (keeps 18).trans ready.layout.general.count, (keeps 19).trans ready.layout.general.scratch,
      (keeps 20).trans ready.layout.general.output⟩, (keeps 21).trans ready.layout.position, ?_,
      (keeps 24).trans ready.layout.compressed⟩
    rw [done.cursorReg, bump]
    unfold target
    rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat]
    congr 2 <;> omega
  obtain ⟨after, advance, pc, state, fixedEnd, memory⟩ := advance_packet entry kind copied done.pc afterCopy
    ((keeps 23).trans ready.widthReg)
  have fixed : FixedRegs cur.cpu after.cpu := by
    intro r stay
    exact (fixedEnd r stay).trans (keeps r (stay.ne (by decide)) (stay.ne (by decide))
      (stay.ne (by decide)) (stay.ne (by decide)) (stay.ne (by decide)))
  refine ⟨after, ?_, pc, state, fixed, ?_⟩
  · simpa only [packetTrace, List.append_assoc] using header.append (copyPath.append advance)
  · rw [memory, done.bytes, headState.memory]
    rfl

end Snappy.FrameCompress.RISCV64

import SnappyProofs.FrameCompress.RISCV64PacketStore
import SnappyProofs.FrameCompress.RISCV64CopyRows

noncomputable section

set_option maxRecDepth 15000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

namespace Snappy.FrameCompress.RISCV64
open LeanRV64D LeanRV64D.Functions SnappyProofs.RISCV64Scalar
open Snappy.Compress.RISCV64
open Snappy.ReadLength.RISCV64 (Event)
open SnappyProofs.ARM64Memory

def CopyKind.headerWord : CopyKind → PacketWord
  | .compressed => .compressedHeader
  | .uncompressed => .rawHeader

def CopyKind.checksumWord : CopyKind → PacketWord
  | .compressed => .compressedChecksum
  | .uncompressed => .rawChecksum

def CopyKind.tag : CopyKind → Addr
  | .compressed => 0
  | .uncompressed => 1

def CopyKind.countReg : CopyKind → Reg
  | .compressed => 7
  | .uncompressed => 23

def CopyKind.sourceReg (kind : CopyKind) (cpu : CPU) : Addr :=
  match kind with | .compressed => cpu.reg 24 | .uncompressed => cpu.reg 9 + cpu.reg 21

def CopyKind.prepareAt : CopyKind → Nat
  | .compressed => 228
  | .uncompressed => 318

def CopyKind.prepareHeader : CopyKind → List Operation
  | .compressed => [.addImm 5 7 4, .cSlli 5 8]
  | .uncompressed => [.addImm 5 23 4, .cSlli 5 8, .orImm 5 5 1]

def CopyKind.prepareCopy : CopyKind → List Operation
  | .compressed => [.cMv 30 24]
  | .uncompressed => [.add 30 9 21, .cMv 7 23]

private theorem header_linked (kind : CopyKind) : Linear kind.prepareAt kind.prepareHeader := by
  cases kind
  · exact .step (reviewed 228) rfl rfl rfl rfl (.step (reviewed 232) rfl rfl rfl rfl (.stop _))
  · exact .step (reviewed 318) rfl rfl rfl rfl (.step (reviewed 322) rfl rfl rfl rfl
      (.step (reviewed 324) rfl rfl rfl rfl (.stop _)))

private theorem source_linked (kind : CopyKind) : Linear (kind.checksumWord.offset + 30) kind.prepareCopy := by
  cases kind
  · exact .step (reviewed 294) rfl rfl rfl rfl (.stop _)
  · exact .step (reviewed 388) rfl rfl rfl rfl (.step (reviewed 392) rfl rfl rfl rfl (.stop _))

def packetHeaderValue (kind : CopyKind) (count : Nat) : Addr :=
  ((BitVec.ofNat 64 count + 4#64) <<< 8) ||| kind.tag

def packetHeaderTrace (p : Placement) (kind : CopyKind) (target : Addr) : List Event :=
  linearTrace p.code kind.prepareAt kind.prepareHeader ++
    packetWordTrace p.code target kind.headerWord ++
    packetWordTrace p.code (target + 4#64) kind.checksumWord ++
    linearTrace p.code (kind.checksumWord.offset + 30) kind.prepareCopy

def packetHeaderMem (memory : Memory) (kind : CopyKind) (target sum : Addr) (count : Nat) : Memory :=
  packetWordMemory (packetWordMemory memory target (packetHeaderValue kind count)) (target + 4#64) sum

structure PacketHead (s : Invocation) (before after : Cursor s) (kind : CopyKind)
    (source target sum : Addr) (count : Nat) : Prop where
  pc : after.cpu.pc = s.place.code + BitVec.ofNat 64 kind.top
  cursor : after.cpu.reg 22 = target + 8#64
  source : after.cpu.reg 30 = source
  lengthReg : after.cpu.reg 7 = BitVec.ofNat 64 count
  registers : ∀ r : Reg, r ≠ 5#5 → r ≠ 6#5 → r ≠ 7#5 → r ≠ 22#5 → r ≠ 30#5 →
    after.cpu.reg r = before.cpu.reg r
  memory : after.memory = packetHeaderMem before.memory kind target sum count

theorem prepare_packet_header {s : Invocation} {image : Encoder.Image} (entry : Entry image s)
    (kind : CopyKind) (cur : Cursor s) {source target sum : Addr} {count : Nat}
    (pc : cur.cpu.pc = s.place.code + BitVec.ofNat 64 kind.prepareAt)
    (targetReg : cur.cpu.reg 22 = target) (checksumReg : cur.cpu.reg 29 = sum)
    (countReg : cur.cpu.reg kind.countReg = BitVec.ofNat 64 count)
    (sourceReg : kind.sourceReg cur.cpu = source)
    (allows : ∀ i < 8, Writable s.place (target + BitVec.ofNat 64 i) 1) :
    ∃ after : Cursor s, Path s.place.code (packetHeaderTrace s.place kind target) cur.machine after.machine ∧
      PacketHead s cur after kind source target sum count := by
  obtain ⟨head, arithmetic, headCPU, headMem⟩ := (header_linked kind).replay entry cur pc
  have pcHeader : head.cpu.pc = s.place.code + BitVec.ofNat 64 kind.headerWord.offset := by
    cases kind <;> simp [headCPU, pc, CopyKind.prepareAt, CopyKind.prepareHeader, CopyKind.headerWord,
      PacketWord.offset, sequence, Operation.apply, Operation.width, CPU.advance, CPU.put, BitVec.add_assoc] <;> rfl
  have value : head.cpu.reg kind.headerWord.reg = packetHeaderValue kind count := by
    cases kind <;> rw [headCPU] <;>
      simp [CopyKind.headerWord, CopyKind.prepareHeader, PacketWord.reg, sequence, Operation.apply,
        Operation.width, Operation.destination, Operation.value, CPU.reg, CPU.put, CPU.advance,
        packetHeaderValue, CopyKind.tag, CopyKind.countReg] at countReg ⊢ <;>
      rw [countReg] <;> rfl
  have headKeeps (r : Reg) (r5 : r ≠ 5#5) : head.cpu.reg r = cur.cpu.reg r := by
    cases kind <;> simp [headCPU, CopyKind.prepareHeader, sequence, Operation.apply, Operation.width,
      Operation.destination, CPU.reg, CPU.put, CPU.advance, r5]
  obtain ⟨header, headerPath, atChecksum, headerTarget, headerKeeps, headerMem⟩ :=
    store_packet_word entry head kind.headerWord pcHeader
      ((headKeeps 22 (by decide)).trans targetReg) value (fun i bound => allows i (by omega))
  have checksumPC : header.cpu.pc = s.place.code + BitVec.ofNat 64 kind.checksumWord.offset := by
    cases kind <;> exact atChecksum
  have checksum : header.cpu.reg kind.checksumWord.reg = sum := by
    have retained := (headerKeeps 29 (by decide) (by decide)).trans ((headKeeps 29 (by decide)).trans checksumReg)
    cases kind <;> exact retained
  have checksumAllows (i : Nat) (iBound : i < 4) : Writable s.place (target + 4#64 + BitVec.ofNat 64 i) 1 := by
    rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat]
    exact allows (4 + i) (by omega)
  obtain ⟨checked, sumPath, pcSetup, checkedTarget, checksumKeeps, storedMem⟩ :=
    store_packet_word entry header kind.checksumWord checksumPC headerTarget checksum checksumAllows
  have kept (r : Reg) (r5 : r ≠ 5#5) (r6 : r ≠ 6#5) (r22 : r ≠ 22#5) :
      checked.cpu.reg r = cur.cpu.reg r :=
    (checksumKeeps r r6 r22).trans ((headerKeeps r r6 r22).trans (headKeeps r r5))
  obtain ⟨after, setup, setupCPU, setupMem⟩ := (source_linked kind).replay entry checked pcSetup
  refine ⟨after, ?_, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · simpa only [packetHeaderTrace, List.append_assoc] using arithmetic.append (headerPath.append (sumPath.append setup))
  · cases kind <;> simp [setupCPU, pcSetup, CopyKind.top, CopyKind.checksumWord, PacketWord.offset, CopyKind.prepareCopy,
      sequence, Operation.apply, Operation.width, CPU.advance, CPU.put, BitVec.add_assoc] <;> rfl
  · cases kind <;> rw [setupCPU] <;> change checked.cpu.reg 22 = _ <;>
      exact checkedTarget.trans (by rw [BitVec.add_assoc]; rfl)
  · cases kind
    · rw [setupCPU]
      change checked.cpu.reg 24 = _
      exact (kept 24 (by decide) (by decide) (by decide)).trans sourceReg
    · rw [setupCPU]
      change checked.cpu.reg 9 + checked.cpu.reg 21 = _
      rw [kept 9 (by decide) (by decide) (by decide), kept 21 (by decide) (by decide) (by decide)]
      exact sourceReg
  · cases kind
    · rw [setupCPU]
      change checked.cpu.reg 7 = _
      exact (kept 7 (by decide) (by decide) (by decide)).trans countReg
    · rw [setupCPU]
      change checked.cpu.reg 23 = _
      exact (kept 23 (by decide) (by decide) (by decide)).trans countReg
  · intro r r5 r6 r7 r22 r30
    cases kind <;> simpa [setupCPU, CopyKind.prepareCopy, sequence, Operation.apply, Operation.width,
      Operation.destination, CPU.reg, CPU.put, CPU.advance, r7, r30] using kept r r5 r6 r22
  · rw [setupMem, storedMem, headerMem, headMem]
    rfl

end Snappy.FrameCompress.RISCV64

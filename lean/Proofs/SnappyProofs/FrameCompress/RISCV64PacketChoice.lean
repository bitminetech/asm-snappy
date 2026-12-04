import SnappyProofs.FrameCompress.RISCV64Restore
import SnappyProofs.FrameCompress.RISCV64GateControl

noncomputable section

set_option maxRecDepth 19000

namespace Snappy.FrameCompress.RISCV64
open LeanRV64D LeanRV64D.Functions SnappyProofs.RISCV64Scalar
open Snappy.Compress.RISCV64
open Snappy.ReadLength.RISCV64 (Event)

private def lengths : List Operation := [.sub 7 7 24, .srli 28 23 3, .sub 28 23 28]

private theorem lengths_linked : Linear 210 lengths :=
  .step (reviewed 210) rfl rfl rfl rfl (.step (reviewed 214) rfl rfl rfl rfl
    (.step (reviewed 218) rfl rfl rfl rfl (.stop _)))

def payloadChoiceTrace (p : Placement) : List Event :=
  [Snappy.ReadLength.RISCV64.site p.code 208 2 [⟨.read, p.stackAt 104, 8⟩]] ++
  linearTrace p.code 210 lengths ++
  [Snappy.ReadLength.RISCV64.site p.code 222 2 [⟨.read, p.stackAt 96, 8⟩],
   Snappy.ReadLength.RISCV64.site p.code 224 4]

def chooseUncompressed (encoded width : Nat) : Prop := width - width / 8 ≤ encoded

instance (encoded width : Nat) : Decidable (chooseUncompressed encoded width) := by
  unfold chooseUncompressed
  infer_instance

structure PacketSelected (start : Invocation) (before after : Cursor start) (encoded width : Nat) (sum : Addr) : Prop where
  pc : after.cpu.pc = start.place.code + (if chooseUncompressed encoded width then 318#64 else 228#64)
  encodedCount : after.cpu.reg 7 = BitVec.ofNat 64 encoded
  checksum : after.cpu.reg 29 = sum
  registers : ∀ r : Reg, r ≠ 7#5 → r ≠ 28#5 → r ≠ 29#5 → after.cpu.reg r = before.cpu.reg r
  memory : after.memory = before.memory

theorem choose_packet {start : Invocation} {image : Encoder.Image} (entry : Entry image start) (cur : Cursor start)
    {encoded width : Nat} {sum : Addr}
    (pc : cur.cpu.pc = start.place.code + 208#64) (sp : cur.cpu.reg 2 = start.place.stack.base)
    (cursorWord : cur.memory.read64 (start.place.stackAt 104) = cur.cpu.reg 24 + BitVec.ofNat 64 encoded)
    (widthReg : cur.cpu.reg 23 = BitVec.ofNat 64 width) (checksumWord : cur.memory.read64 (start.place.stackAt 96) = sum)
    (encodedFits : encoded < 2 ^ 64) (widthFits : width ≤ 65536) :
    ∃ finish : Cursor start, Path start.place.code (payloadChoiceTrace start.place) cur.machine finish.machine ∧
      PacketSelected start cur finish encoded width sum := by
  obtain ⟨pointer, loadPointer, pointerCPU, pointerMem⟩ :=
    loadStackAt entry cur (site := reviewed 208) rfl pc ⟨13, by decide⟩ 7 sp ⟨rfl, rfl⟩
  have pc210 : pointer.cpu.pc = start.place.code + 210#64 := by
    rw [pointerCPU]
    change cur.cpu.pc + 2#64 = _
    rw [pc, BitVec.add_assoc]
    rfl
  obtain ⟨count, lengthPath, lengthsCPU, lengthsMem⟩ := lengths_linked.replay entry pointer pc210
  have pc222 : count.cpu.pc = start.place.code + 222#64 := by
    simp only [lengthsCPU, lengths, sequence, List.foldl_cons, List.foldl_nil, Operation.apply, Operation.width,
      CPU.advance, CPU.put, pc210, BitVec.add_assoc]
    rfl
  have stable (r : Reg) (r7 : r ≠ 7#5) (r28 : r ≠ 28#5) : count.cpu.reg r = cur.cpu.reg r := by
    rw [lengthsCPU, pointerCPU]
    simp [lengths, sequence, Operation.apply, Operation.width, Operation.destination, CPU.advance, CPU.reg, CPU.put,
      r7, r28]
  obtain ⟨checked, loadChecksum, checksumCPU, checksumMem⟩ :=
    loadStackAt entry count (site := reviewed 222) rfl pc222 ⟨12, by decide⟩ 29
      ((stable 2 (by decide) (by decide)).trans sp) ⟨rfl, rfl⟩
  have pc224 : checked.cpu.pc = start.place.code + 224#64 := by
    rw [checksumCPU]
    change count.cpu.pc + 2#64 = _
    rw [pc222, BitVec.add_assoc]
    rfl
  obtain ⟨finish, choice, choiceCPU, choiceMem⟩ := branch_row entry checked (offset := 224) (target := 318)
    7 28 94 .BGEU rfl rfl pc224 ⟨rfl, rfl⟩ (by decide +kernel) (by decide)
  have encodedWord : checked.cpu.reg 7 = BitVec.ofNat 64 encoded := by
    rw [checksumCPU, lengthsCPU, pointerCPU]
    change cur.memory.read64 (start.place.stackAt 104) - cur.cpu.reg 24 = _
    rw [cursorWord]
    bv_omega
  have threshold : checked.cpu.reg 28 = BitVec.ofNat 64 (width - width / 8) := by
    rw [checksumCPU, lengthsCPU, pointerCPU]
    change cur.cpu.reg 23 - (cur.cpu.reg 23 >>> 3) = _
    rw [widthReg]
    apply BitVec.eq_of_toNat_eq
    have fits : width < 2 ^ 64 := by omega
    have shifted : ((BitVec.ofNat 64 width) >>> 3).toNat = width / 8 := by
      rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.mod_eq_of_lt fits, Nat.shiftRight_eq_div_pow]
    have divisible : ((BitVec.ofNat 64 width) >>> 3) ≤ BitVec.ofNat 64 width := by
      change ((BitVec.ofNat 64 width) >>> 3).toNat ≤ (BitVec.ofNat 64 width).toNat
      rw [shifted, BitVec.toNat_ofNat, Nat.mod_eq_of_lt fits]
      omega
    rw [BitVec.toNat_sub_of_le divisible, shifted, BitVec.toNat_ofNat, Nat.mod_eq_of_lt fits,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : width - width / 8 < 2 ^ 64)]
  have branch : branchTaken .BGEU (checked.cpu.reg 7) (checked.cpu.reg 28) =
      decide (chooseUncompressed encoded width) := by
    rw [encodedWord, threshold]
    change decide ((BitVec.ofNat 64 (width - width / 8)).toNat ≤ (BitVec.ofNat 64 encoded).toNat) = _
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt encodedFits, Nat.mod_eq_of_lt (by omega : width - width / 8 < 2 ^ 64)]
    rfl
  refine ⟨finish, .step loadPointer (lengthPath.append (.step loadChecksum (.step choice (.done _)))), ?_⟩
  refine ⟨?_, ?_, ?_, ?_, choiceMem.trans (checksumMem.trans (lengthsMem.trans pointerMem))⟩
  · rw [choiceCPU, branch]
    by_cases fallback : chooseUncompressed encoded width <;> simp [fallback]
  · rw [choiceCPU]
    exact encodedWord
  · rw [choiceCPU, checksumCPU]
    change count.memory.read64 (start.place.stackAt 96) = _
    rw [lengthsMem, pointerMem, checksumWord]
  · intro r r7 r28 r29
    rw [choiceCPU, checksumCPU]
    simpa [CPU.reg, CPU.advance, CPU.put, r29] using stable r r7 r28

end Snappy.FrameCompress.RISCV64

import SnappyProofs.FrameCompress.RISCV64Restore
import SnappyProofs.GetUncompressedLength.RISCV64Cursor
import SnappyProofs.FrameCompress.RISCV64Expected
import SnappyProofs.FrameCompress.RISCV64Store
import SnappyProofs.FrameCompress.RISCV64JumpControl

noncomputable section

set_option maxRecDepth 18000
set_option maxHeartbeats 4000000

namespace Snappy.FrameCompress.RISCV64
open LeanRV64D LeanRV64D.Functions SnappyProofs.RISCV64Scalar SnappyProofs.ARM64Memory
open Snappy.Compress.RISCV64
open Snappy.ReadLength.RISCV64 (Event Region site containsOffset)
open Snappy.GetUncompressedLength.RISCV64 (byteOffsetNat)

private def finishWords : List Operation := [.sub 5 22 20, .cAddImm 5 (-24), .cLi 6 24]

private theorem finishWords_linked : Linear 418 finishWords :=
  .step (reviewed 418) rfl rfl rfl rfl (.step (reviewed 422) rfl rfl rfl rfl
    (.step (reviewed 424) rfl rfl rfl rfl (.stop _)))

private theorem success_linked : Linear 434 [.cLi 10 0] :=
  .step (reviewed 434) rfl rfl rfl rfl (.stop _)

def publishTrace (p : Placement) : List Event :=
  linearTrace p.code 418 finishWords ++
    [site p.code 426 4 [⟨.write,p.output.base + 8#64,8⟩],
     site p.code 430 4 [⟨.write,p.output.base + 16#64,8⟩],
     site p.code 434 2, site p.code 436 2]

def publishMem (p : Placement) (m : Memory) (length : Nat) : Memory :=
  (m.write64 (p.output.base + 8#64) 24#64).write64 (p.output.base + 16#64) (BitVec.ofNat 64 length)

private theorem outputHeaderValid {s : Invocation} (entry : Entry rawImage s) (space : ProducesOutput s.place) :
    (⟨s.place.output.base + 8#64, 16⟩ : Region).valid := by
  have range := entry.native s.place.output (by simp)
  have total := entry.outputGeometric.2
  have room := space.2
  unfold requiredCapacity NativeExtent at *
  change (s.place.output.base + 8#64).toNat + 16 ≤ 2 ^ 64
  rw [byteOffsetNat (entry.valid s.place.output (by simp)) (by omega : 8 < s.place.output.size)]
  omega

private theorem headerWritable {s : Invocation} (entry : Entry rawImage s) (space : ProducesOutput s.place)
    {i n : Nat} (bound : i + n ≤ 16) (pos : 0 < n) :
    Writable s.place (s.place.output.base + 8#64 + BitVec.ofNat 64 i) n :=
  .inr (.inl ⟨space, containsOffset (outputHeaderValid entry space) bound pos⟩)

private theorem outputHeaderAligned {s : Invocation} (entry : Entry rawImage s) (space : ProducesOutput s.place)
    {i : Nat} (bound : i < 24) (align : i % 8 = 0) : (s.place.output.base + BitVec.ofNat 64 i).toNat % 8 = 0 := by
  have extent := entry.outputGeometric.2
  have room := space.2
  unfold requiredCapacity at room
  rw [byteOffsetNat (entry.valid s.place.output (by simp)) (by omega), Nat.add_mod, align, entry.alignment.2.2.2.1]

theorem publish_frame {s : Invocation} (entry : Entry rawImage s) (cur : Cursor s) {length : Nat}
    (pc : cur.cpu.pc = s.place.code + 418#64) (dst : cur.cpu.reg 20 = s.place.output.base)
    (pointer : cur.cpu.reg 22 = s.place.output.base + BitVec.ofNat 64 (24 + length))
    (space : ProducesOutput s.place) :
    ∃ after : Cursor s, Path s.place.code (publishTrace s.place) cur.machine after.machine ∧
      after.cpu.pc = s.place.code + 440#64 ∧ after.cpu.reg 10#5 = 0#64 ∧
      (∀ r : Reg, r ≠ 5#5 → r ≠ 6#5 → r ≠ 10#5 → after.cpu.reg r = cur.cpu.reg r) ∧
      after.memory = publishMem s.place cur.memory length := by
  obtain ⟨fields, compute, cpu, mem⟩ := finishWords_linked.replay entry cur pc
  have at426 : fields.cpu.pc = s.place.code + 426#64 := by
    simp only [cpu, sequence, finishWords, List.foldl_cons, List.foldl_nil, Operation.apply, Operation.width,
      CPU.advance, CPU.put, pc, BitVec.add_assoc]
    rfl
  have out : fields.cpu.reg 20 = s.place.output.base := by rw [cpu]; exact dst
  have offsetWord : fields.cpu.reg 6 = 24#64 := by rw [cpu]; rfl
  have lengthWord : fields.cpu.reg 5 = BitVec.ofNat 64 length := by
    rw [cpu]
    change cur.cpu.reg 22 - cur.cpu.reg 20 + (-24 : Addr) = _
    rw [pointer, dst, BitVec.ofNat_add]
    bv_omega
  have offsetOwned : Writable s.place (s.place.output.base + 8#64) 8 := by
    simpa using headerWritable entry space (i := 0) (n := 8) (by decide) (by decide)
  have offsetLanes (i : Nat) (small : i < 8) : Writable s.place (s.place.output.base + 8#64 + BitVec.ofNat 64 i) 1 :=
    headerWritable entry space (by omega) (by decide)
  obtain ⟨first, storeOffset, firstCPU, firstMem⟩ := storeRow entry fields (site := reviewed 426) .double 20 6 8
    rfl rfl at426 ⟨rfl, rfl⟩ (by change fields.cpu.reg 20 + 8#64 = _; rw [out]) offsetOwned
    (.inr ⟨.inr (.inr rfl), outputHeaderAligned entry space (i := 8) (by decide) (by decide)⟩) offsetLanes
  have at430 : first.cpu.pc = s.place.code + 430#64 := by
    rw [firstCPU]
    change fields.cpu.pc + 4#64 = _
    rw [at426, BitVec.add_assoc]
    rfl
  have offsetGap : s.place.output.base + 8#64 + 8#64 = s.place.output.base + 16#64 := by
    rw [BitVec.add_assoc]
    rfl
  have lengthOwned : Writable s.place (s.place.output.base + 16#64) 8 := by
    rw [← offsetGap]
    exact headerWritable entry space (i := 8) (n := 8) (by decide) (by decide)
  have lengthLanes (i : Nat) (small : i < 8) : Writable s.place (s.place.output.base + 16#64 + BitVec.ofNat 64 i) 1 := by
    rw [← offsetGap, BitVec.add_assoc, BitVec.ofNat_add_ofNat]
    exact headerWritable entry space (i := 8 + i) (n := 1) (by omega) (by decide)
  obtain ⟨second, storeLength, secondCPU, secondMem⟩ := storeRow entry first (site := reviewed 430) .double 20 5 16
    rfl rfl at430 ⟨rfl,rfl⟩ (by rw [firstCPU]; change fields.cpu.reg 20 + 16#64 = _; rw [out]) lengthOwned
    (.inr ⟨.inr (.inr rfl), outputHeaderAligned entry space (i := 16) (by decide) (by decide)⟩) lengthLanes
  have at434 : second.cpu.pc = s.place.code + 434#64 := by
    rw [secondCPU]
    change first.cpu.pc + 4#64 = _
    rw [at430, BitVec.add_assoc]
    rfl
  obtain ⟨status, ok, statusCPU, statusMem⟩ := success_linked.replay entry second at434
  have at436 : status.cpu.pc = s.place.code + 436#64 := by
    rw [statusCPU]
    change second.cpu.pc + 2#64 = _
    rw [at434, BitVec.add_assoc]
    rfl
  obtain ⟨after, jumped, afterCPU, afterMem⟩ := jumpRow entry status (offset := 436) (target := 440)
    2 4 rfl rfl at436 ⟨rfl,rfl⟩ rfl (by decide +kernel) (by decide)
  refine ⟨after, compute.append (.step storeOffset (.step storeLength (ok.append (.step jumped (.done _))))),
    by rw [afterCPU], by rw [afterCPU, statusCPU]; rfl, ?_, ?_⟩
  · intro r h5 h6 h10
    rw [afterCPU, statusCPU, secondCPU, firstCPU, cpu]
    simp [finishWords, sequence, Operation.apply, Operation.width, Operation.destination, CPU.advance, CPU.reg, CPU.put,
      h5, h6, h10]
  · rw [afterMem, statusMem]
    change second.memory = writeByteList first.memory
      (storeBytes (n := 8) (s.place.output.base + 16#64) ((first.cpu.reg 5).setWidth 64)) at secondMem
    change first.memory = writeByteList fields.memory
      (storeBytes (n := 8) (s.place.output.base + 8#64) ((fields.cpu.reg 6).setWidth 64)) at firstMem
    rw [secondMem, writeByteList_store_eight, firstMem, writeByteList_store_eight, firstCPU, mem]
    change ((cur.memory.write64 (s.place.output.base + 8#64) ((fields.cpu.reg 6).setWidth 64)).write64
      (s.place.output.base + 16#64) ((fields.cpu.reg 5).setWidth 64)) = _
    rw [offsetWord, lengthWord, BitVec.setWidth_eq, BitVec.setWidth_eq]
    rfl

end Snappy.FrameCompress.RISCV64

import SnappyProofs.FrameCompress.RISCV64CopyRows

noncomputable section

set_option maxRecDepth 15000
set_option maxHeartbeats 16000000
set_option linter.unusedSimpArgs false

namespace Snappy.FrameCompress.RISCV64
open LeanRV64D LeanRV64D.Functions SnappyProofs.RISCV64Scalar
open Snappy.Compress.RISCV64
open Snappy.ReadLength.RISCV64 (Event site)
open LeanRV64D.Functions

def copyMem (m : Memory) (dst : Addr) : List UInt8 → Memory
  | [] => m
  | first :: tail => copyMem (m.write8 dst first.toBitVec) (dst + 1#64) tail

def copyTrace (p : Placement) (kind : CopyKind) (source target : Addr) : Nat → List Event
  | 0 => [site p.code kind.top 4]
  | count + 1 =>
    [site p.code kind.top 4, site p.code (kind.top + 4) 4 [⟨.read,source,1⟩],
      site p.code (kind.top + 8) 4 [⟨.write,target,1⟩]] ++
    linearTrace p.code (kind.top + 12) copyAdvanceOps ++ [site p.code (kind.top + 18) 2] ++
    copyTrace p kind (source + 1#64) (target + 1#64) count

structure CopyReady (p : Placement) (cur : CPU) (memory : Memory) (kind : CopyKind)
    (source target : Addr) (bytes : List UInt8) : Prop where
  pc : cur.pc = p.code + BitVec.ofNat 64 kind.top
  sourceReg : cur.reg 30 = source
  cursorReg : cur.reg 22 = target
  countReg : cur.reg 7 = BitVec.ofNat 64 bytes.length
  lengthSafe : bytes.length < 2 ^ 64
  disjoint : ∀ i < bytes.length, ∀ j < bytes.length, source + BitVec.ofNat 64 i ≠ target + BitVec.ofNat 64 j
  read : ∀ i < bytes.length, Readable p (source + BitVec.ofNat 64 i) 1
  write : ∀ i < bytes.length, Writable p (target + BitVec.ofNat 64 i) 1
  input : ∀ i b, bytes[i]? = some b → memory.read8 (source + BitVec.ofNat 64 i) = b.toBitVec

structure CopyDone (start : Invocation) (cur finish : Cursor start) (kind : CopyKind) (source target : Addr)
    (bytes : List UInt8) : Prop where
  pc : finish.cpu.pc = start.place.code + BitVec.ofNat 64 (kind.top + 20)
  sourceReg : finish.cpu.reg 30 = source + BitVec.ofNat 64 bytes.length
  cursorReg : finish.cpu.reg 22 = target + BitVec.ofNat 64 bytes.length
  countReg : finish.cpu.reg 7 = 0#64
  kept : ∀ r : Reg, r ≠ 6#5 → r ≠ 7#5 → r ≠ 22#5 → r ≠ 30#5 → finish.cpu.reg r = cur.cpu.reg r
  bytes : finish.memory = copyMem cur.memory target bytes

private theorem bump (ptr : Addr) (i : Nat) :
    ptr + 1#64 + BitVec.ofNat 64 i = ptr + BitVec.ofNat 64 (1 + i) := by
  rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat]

theorem copy_loop {start : Invocation} {raw : Encoder.Image} (entry : Entry raw start) (kind : CopyKind)
    {cur : Cursor start} {source target : Addr} {bytes : List UInt8}
    (ready : CopyReady start.place cur.cpu cur.memory kind source target bytes) :
    ∃ finish : Cursor start,
      Path start.place.code (copyTrace start.place kind source target bytes.length) cur.machine finish.machine ∧
      CopyDone start cur finish kind source target bytes := by
  induction bytes generalizing cur source target with
  | nil =>
    obtain ⟨after, first, view, mem⟩ := copyGuard entry cur kind ready.pc
    have none : cur.cpu.reg 7 = 0#64 := ready.countReg
    refine ⟨after, .step first (.done _), ⟨?_, ?_, ?_, ?_, ?_, mem⟩⟩
    · rw [view, none]
      simp
    · rw [view]
      change cur.cpu.reg 30 = source + 0#64
      rw [BitVec.add_zero]
      exact ready.sourceReg
    · rw [view]
      change cur.cpu.reg 22 = target + 0#64
      rw [BitVec.add_zero]
      exact ready.cursorReg
    · rw [view]
      exact none
    · intro r _ _ _ _
      rw [view]
      rfl
  | cons head tail ih =>
    obtain ⟨guarded, guard, guardedCPU, guardedMem⟩ := copyGuard entry cur kind ready.pc
    have notEmpty : cur.cpu.reg 7 ≠ (0 : Addr) := by
      intro empty
      have n := congrArg BitVec.toNat (ready.countReg.symm.trans empty)
      have bound := ready.lengthSafe
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : (head :: tail).length < 2 ^ 64)] at n
      simp at n
    have pcRead : guarded.cpu.pc = start.place.code + BitVec.ofNat 64 (kind.top + 4) := by
      rw [guardedCPU]
      change start.place.code + BitVec.ofNat 64 (if cur.cpu.reg 7 = (0 : Addr) then kind.top + 20 else kind.top + 4) = _
      rw [ite_eq_right notEmpty]
    have srcHead : guarded.cpu.reg 30 = source := by rw [guardedCPU]; exact ready.sourceReg
    have dstHead : guarded.cpu.reg 22 = target := by rw [guardedCPU]; exact ready.cursorReg
    have readHead : Readable start.place source 1 := by
      have h := ready.read 0 (by simp)
      change Readable start.place (source + 0#64) 1 at h
      rwa [BitVec.add_zero] at h
    have writeHead : Writable start.place target 1 := by
      have h := ready.write 0 (by simp)
      change Writable start.place (target + 0#64) 1 at h
      rwa [BitVec.add_zero] at h
    obtain ⟨loaded, read, loadCPU, loadMem⟩ := copyRead entry guarded kind pcRead (srcHead.symm ▸ readHead)
    have pcWrite : loaded.cpu.pc = start.place.code + BitVec.ofNat 64 (kind.top + 8) := by
      rw [loadCPU]
      change guarded.cpu.pc + 4#64 = _
      rw [pcRead, BitVec.add_assoc, BitVec.ofNat_add_ofNat]
    have outputHead : loaded.cpu.reg 22 = target := by rw [loadCPU]; exact dstHead
    obtain ⟨stored, write, storeCPU, storeMem⟩ := copyWrite entry loaded kind pcWrite (outputHead.symm ▸ writeHead)
    have pcAdvance : stored.cpu.pc = start.place.code + BitVec.ofNat 64 (kind.top + 12) := by
      rw [storeCPU]
      change loaded.cpu.pc + 4#64 = _
      rw [pcWrite, BitVec.add_assoc, BitVec.ofNat_add_ofNat]
    obtain ⟨advanced, moves, advancedCPU, advancedMem⟩ := copyAdvance entry stored kind pcAdvance
    have pcJump : advanced.cpu.pc = start.place.code + BitVec.ofNat 64 (kind.top + 18) := by
      rw [advancedCPU]
      change stored.cpu.pc + 2#64 + 2#64 + 2#64 = _
      rw [pcAdvance]
      simp only [BitVec.add_assoc, BitVec.ofNat_add_ofNat]
    obtain ⟨next, jumped, nextCPU, nextMem⟩ := copyRepeat entry advanced kind pcJump
    have value : (loaded.cpu.reg 6).setWidth 8 = head.toBitVec := by
      rw [loadCPU]
      change ((guarded.memory.read8 (guarded.cpu.reg 30)).zeroExtend 64).setWidth 8 = _
      rw [srcHead, guardedMem, BitVec.zeroExtend_eq_setWidth, BitVec.setWidth_setWidth_of_le _ (by decide : 8 ≤ 64), BitVec.setWidth_eq]
      have h := ready.input 0 head rfl
      change cur.memory.read8 (source + 0#64) = _ at h
      simpa only [BitVec.add_zero] using h
    have memory : next.memory = cur.memory.write8 target head.toBitVec := by
      rw [nextMem, advancedMem, storeMem, loadMem, guardedMem, outputHead, value]
    have sourceNext : next.cpu.reg 30 = source + 1#64 := by
      rw [nextCPU, advancedCPU, storeCPU, loadCPU]
      change guarded.cpu.reg 30 + ((1#6).signExtend 12).signExtend 64 = _
      rw [srcHead]
      rfl
    have destNext : next.cpu.reg 22 = target + 1#64 := by
      rw [nextCPU, advancedCPU, storeCPU, loadCPU]
      change guarded.cpu.reg 22 + ((1#6).signExtend 12).signExtend 64 = _
      rw [dstHead]
      rfl
    have countNext : next.cpu.reg 7 = BitVec.ofNat 64 tail.length := by
      rw [nextCPU, advancedCPU, storeCPU, loadCPU, guardedCPU]
      change cur.cpu.reg 7 + ((-1#6).signExtend 12).signExtend 64 = _
      rw [ready.countReg, List.length_cons, BitVec.ofNat_add]
      change BitVec.ofNat 64 tail.length + 1#64 + (-1#64) = _
      rw [BitVec.add_assoc]
      exact BitVec.add_zero _
    have keep (r : Reg) (a : r ≠ 6#5) (b : r ≠ 7#5) (c : r ≠ 22#5) (d : r ≠ 30#5) :
        next.cpu.reg r = cur.cpu.reg r := by
      rw [nextCPU, advancedCPU, storeCPU, loadCPU, guardedCPU]
      simp [sequence, copyAdvanceOps, Operation.apply, Operation.width, Operation.destination, CPU.reg, CPU.put,
        CPU.advance, a, b, c, d]
    have tailReady : CopyReady start.place next.cpu next.memory kind (source + 1#64) (target + 1#64) tail := by
      refine ⟨by rw [nextCPU], sourceNext, destNext, countNext, by have := ready.lengthSafe; simp at this; omega,
        ?_, ?_, ?_, ?_⟩
      · intro i hi j hj
        rw [bump, bump]
        exact ready.disjoint (1 + i) (by simp; omega) (1 + j) (by simp; omega)
      · intro i hi
        rw [bump]
        exact ready.read (1 + i) (by simp; omega)
      · intro i hi
        rw [bump]
        exact ready.write (1 + i) (by simp; omega)
      · intro i b hb
        have index : i < tail.length := (List.getElem?_eq_some_iff.mp hb).1
        have apart := ready.disjoint (1 + i) (by simp; omega) 0 (by simp)
        change source + BitVec.ofNat 64 (1 + i) ≠ target + 0#64 at apart
        rw [BitVec.add_zero] at apart
        rw [memory, bump]
        simp only [Arm64.Memory.read8, Arm64.Memory.write8, apart, ite_false]
        exact ready.input (1 + i) b (by rw [Nat.add_comm 1]; exact hb)
    obtain ⟨finish, executeTail, result⟩ := ih tailReady
    have trace : copyTrace start.place kind source target (head :: tail).length =
        [site start.place.code kind.top 4, site start.place.code (kind.top + 4) 4 [⟨.read,source,1⟩],
          site start.place.code (kind.top + 8) 4 [⟨.write,target,1⟩]] ++
        linearTrace start.place.code (kind.top + 12) copyAdvanceOps ++ [site start.place.code (kind.top + 18) 2] ++
        copyTrace start.place kind (source + 1#64) (target + 1#64) tail.length := rfl
    rw [srcHead] at read
    rw [outputHead] at write
    refine ⟨finish, ?_, ⟨result.pc, ?_, ?_, result.countReg, ?_, ?_⟩⟩
    · rw [trace]
      exact ((((Path.step guard (.step read (.step write (.done _)))).append moves).append
        (.step jumped (.done _))).append executeTail)
    · rw [result.sourceReg, bump]
      simp only [List.length_cons, Nat.add_comm 1]
    · rw [result.cursorReg, bump]
      simp only [List.length_cons, Nat.add_comm 1]
    · intro r a b c d
      exact (result.kept r a b c d).trans (keep r a b c d)
    · rw [result.bytes, memory]
      rfl

end Snappy.FrameCompress.RISCV64

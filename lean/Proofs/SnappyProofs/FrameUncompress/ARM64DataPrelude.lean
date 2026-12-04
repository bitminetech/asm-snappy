import SnappyProofs.FrameUncompress.ARM64DispatchBody
import SnappyProofs.FrameUncompress.ARM64LocalWord
import SnappyProofs.FrameUncompress.ARM64DataView
import SnappyProofs.FrameUncompress.ARM64DataTrace

namespace Snappy.FrameUncompress.ARM64

open Arm64 SnappyReference
open Snappy.ReadLength.ARM64 (containsOffset)
open Snappy.UncompressBlock.ARM64 (Access ByteView)

set_option maxRecDepth 25000
set_option maxHeartbeats 7400000

theorem LoopReady.resume {origin : Invocation} {before after : State} {used : Nat} {out : ByteArray}
    (ready : LoopReady origin before used out) (frame : FrameReady origin after)
    (memory : MemoryFrame origin after.mem) (live : SameLoopRegisters after before)
    (bytes : ByteView after.mem (origin.output + 24#64) out)
    (capacity : after.mem.read64 origin.output = origin.cpu.mem.read64 origin.output) :
    LoopReady origin (after.setPC (origin.code + 88#64)) used out := by
  have stable : FrameReady origin (after.setPC (origin.code + 88#64)) :=
    ⟨frame.image, frame.running, frame.saved, frame.frame, frame.aligned, frame.readable, frame.vectors⟩
  exact ⟨rfl, stable, memory,
    (live 19 (by decide) (by decide)).trans ready.input,
    (congrArg (fun a : Addr => a.toNat) (live 20 (by decide) (by decide))).trans ready.sourceSize,
    (congrArg (fun a : Addr => a.toNat) (live 21 (by decide) (by decide))).trans ready.wanted,
    (live 22 (by decide) (by decide)).trans ready.output,
    (live 23 (by decide) (by decide)).trans ready.report,
    (congrArg (fun a : Addr => a.toNat) (live 24 (by decide) (by decide))).trans ready.index,
    (congrArg (fun a : Addr => a.toNat) (live 25 (by decide) (by decide))).trans ready.produced,
    (live 26 (by decide) (by decide)).trans ready.first,
    (live 27 (by decide) (by decide)).trans ready.outputData,
    ready.inputRange, ready.outputRange, ready.enough, bytes, capacity⟩

private theorem checksumGuardRegisters (base : Addr) (s : State) :
    SameLoopRegisters (checksumRoom base s) s := by
  intro i _ _
  rfl

structure DataAt (origin : Invocation) (s : State) (used : Nat) (out : ByteArray) (tag : UInt8) (size : Nat) : Prop where
  ready : LoopReady origin (s.setPC (origin.code + 88#64)) used out
  pc : s.pc = origin.code + (if tag = 0 then 284#64 else 212#64)
  bodySize : (s.readReg64 .x28).toNat = size
  payload : s.readReg64 .x12 = origin.data + BitVec.ofNat 64 (used + 8)
  payloadSize : (s.readReg64 .x14).toNat = size - 4
  quota : (s.readReg64 .x15).toNat = LoopNeed origin out
  inSource : used + 4 + size ≤ origin.bytes.size
  hasChecksum : 4 ≤ size
  digest : s.mem.read32 (s.sp + 128#64) =
    origin.cpu.mem.read32 (origin.data + BitVec.ofNat 64 (used + 4))

theorem beginDataBody {origin : Invocation} {s : State} {used size : Nat} {out : ByteArray} {tag : UInt8}
    (entry : Entry origin) (body : BodyAt origin s used out tag size) (dataTag : tag.toNat ≤ 1) :
    ∃ final count trace, ActualPath origin count trace s final ∧ count ≤ 7 ∧ (∀ earlier, Owned origin earlier trace) ∧
      trace = dataBodyTrace origin used size ∧
      if size < 4 then LoopFailure origin final .chunkLength else DataAt origin final used out tag size := by
  have notID : tag ≠ 255 := by intro same; rw [same] at dataTag; contradiction
  have smallTag : ¬1 < tag.toNat := by omega
  have startPC : s.pc = origin.code + 184#64 := by
    simpa only [ite_eq_right notID, ite_eq_right smallTag] using body.atPC
  obtain ⟨rows, check, count, listed⟩ := checkChecksumRoom (s := s) body.ready.frame.image body.ready.frame.running startPC
  have pure : ∀ site : Site, site.val ∈ [46, 47] → (decoded site).any noData = true := by decide +kernel
  obtain ⟨guardPath, guardOwned⟩ := stepsOnly entry check listed pure
  let guarded := checksumRoom origin.code s
  have before : LoopReady origin (guarded.setPC (origin.code + 88#64)) used out :=
    body.ready.readOnly (after := guarded) rfl rfl rfl rfl (checksumGuardRegisters origin.code s)
  have frame : FrameReady origin guarded := by
    have f := before.frame
    exact ⟨f.image, f.running, f.saved, f.frame, f.aligned, f.readable, f.vectors⟩
  have guardPC : guarded.pc = origin.code + (if size < 4 then 520#64 else 192#64) := by
    change origin.code + (if (s.readReg64 .x28).toNat < 4 then 520#64 else 192#64) = _
    rw [body.length]
  by_cases short : size < 4
  · rw [ite_eq_left short] at guardPC
    refine ⟨guarded, 2, _, count ▸ guardPath, by decide, guardOwned, ?_, ?_⟩
    · simp [dataBodyTrace, ite_eq_left short]
    · rw [ite_eq_left short]
      exact ⟨frame, before.memory, guardPC, by decide, before.capacity⟩
  rw [ite_eq_right short] at guardPC
  have fit : 4 ≤ size := by omega
  have sourceFit := body.fits
  have inputValid := entry.valid (dataRegion origin) (by simp [borrowedRegions])
  have addr : guarded.readReg64 .x12 = origin.data + BitVec.ofNat 64 (used + 4) := body.address
  have src : (dataRegion origin).contains ⟨guarded.readReg64 .x12, 4⟩ := by
    rw [addr]
    exact containsOffset inputValid (i := used + 4) (by change used + 4 + 4 ≤ origin.bytes.size; omega) (by decide)
  have readable := before.memory.readGrant entry (region := dataRegion origin) (by simp [borrowedRegions])
    _ _ (by decide) src
  have slot := localFrameWord entry frame (offset := 128) (by decide)
  have writable := before.memory.writeGrant entry (region := frameRegion origin) (by simp [mutableRegions])
    _ _ (by decide) slot
  have separate : StackCodeSeparate origin.code guarded.sp := by
    rw [liveFrameBase entry frame]
    exact codeApartFromFrame entry
  obtain ⟨save, _⟩ :=
    prepareData (s := guarded) frame.image frame.running guardPC readable frame.aligned writable separate
  let final := dataPrepared origin.code guarded
  let value := (guarded.mem.read32 (guarded.readReg64 .x12)).zeroExtend 64
  have post := preparedData origin.code guarded
  have memory : MemoryFrame origin final.mem := by
    rw [post.memory]
    exact before.memory.writeWord entry (by simp [mutableRegions]) slot value
  have vectors : final.vregs = guarded.vregs := rfl
  have nextFrame := frame.afterLocalWord (after := final) entry post.stack post.status vectors 128
    (by decide) (by decide) value post.memory memory
  have capacity : final.mem.read64 origin.output = origin.cpu.mem.read64 origin.output := by
    rw [post.memory, outputCapacityAfterLocalWord entry frame (offset := 128) (by decide) value]
    exact before.capacity
  have outputBytes : ByteView final.mem (origin.output + 24#64) out := by
    rw [post.memory]
    exact outputViewAfterLocalWord entry frame (offset := 128) (by decide) value
      (by have := before.enough; have := before.outputRange; omega) before.view
  have stable := before.resume nextFrame memory post.live outputBytes capacity
  have tagValue : guarded.readReg32 .x10 = tag.toBitVec.zeroExtend 32 := body.kind
  have choose : guarded.readReg32 .x10 = 0#32 ↔ tag = 0 := by
    have tagNat : (guarded.readReg32 .x10).toNat = tag.toNat := by
      rw [tagValue, BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth_of_le (by decide : 8 ≤ 32),
        UInt8.toNat_toBitVec]
    constructor
    · intro h
      rw [h] at tagNat
      exact UInt8.toNat_inj.mp tagNat.symm
    · intro h
      rw [tagValue, h]
      rfl
  have pc : final.pc = origin.code + (if tag = 0 then 284#64 else 212#64) := by
    simpa only [choose] using post.pc
  have extent : (guarded.readReg64 .x28).toNat = size := body.length
  have sizeEq : (final.readReg64 .x14).toNat = size - 4 := by
    have range : (4#64).toNat ≤ (guarded.readReg64 .x28).toNat := by rw [extent]; exact fit
    rw [post.length, BitVec.toNat_sub_of_le range, extent]
    rfl
  have quota : (final.readReg64 .x15).toNat = LoopNeed origin out := by
    have live : (guarded.readReg64 .x25).toNat ≤ (guarded.readReg64 .x21).toNat := by
      rw [show (guarded.readReg64 .x25).toNat = out.size from before.produced,
        show (guarded.readReg64 .x21).toNat = origin.length from before.wanted]
      exact before.outputRange
    rw [post.needed, BitVec.toNat_sub_of_le live]
    rw [show (guarded.readReg64 .x21).toNat = origin.length from before.wanted,
      show (guarded.readReg64 .x25).toNat = out.size from before.produced]
    rfl
  have digest : final.mem.read32 (final.sp + 128#64) =
      origin.cpu.mem.read32 (origin.data + BitVec.ofNat 64 (used + 4)) := by
    rw [post.stack, suppliedChecksum, ← addr]
    apply SnappyProofs.ARM64Memory.read32_eq_of_cells
    intro i within
    exact before.memory.borrowed entry (region := dataRegion origin) (by simp [borrowedRegions])
      (regionLane inputValid src within)
  have dataAddr : final.readReg64 .x12 = origin.data + BitVec.ofNat 64 (used + 8) := by
    rw [post.payload, addr, BitVec.add_assoc, ← BitVec.ofNat_add]
  refine ⟨final, rows.length + 5, _, guardPath.append (wrapperNativePath entry save), by omega,
    (fun earlier => (guardOwned earlier).join (preparedDataOwned entry save src slot _)), ?_, ?_⟩
  · rw [dataBodyTrace, ite_eq_right short, preparedDataTraceActual save, addr, liveFrameBase entry frame]
  · rw [ite_eq_right short]
    exact ⟨stable, pc, (congrArg (fun a : Addr => a.toNat) post.size).trans extent,
      dataAddr, sizeEq, quota, sourceFit, fit, digest⟩

end Snappy.FrameUncompress.ARM64

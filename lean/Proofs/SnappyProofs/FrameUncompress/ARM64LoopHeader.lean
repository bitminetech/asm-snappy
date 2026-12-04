import SnappyProofs.FrameUncompress.ARM64LoopInvariant

namespace Snappy.FrameUncompress.ARM64

open Arm64
open Snappy.ReadLength.ARM64 (containsOffset)

set_option maxRecDepth 22000
set_option maxHeartbeats 6000000

theorem demandBranch {origin : Invocation} {s : State} {used : Nat} {output : ByteArray}
    (ready : LoopReady origin s used output) :
    ∃ rows, WrapperSteps origin.code rows s (demandTest origin.code s) ∧ rows.length = 2 ∧
      (demandTest origin.code s).pc = origin.code + (if output.size = origin.length then 468#64 else 96#64) ∧
      rows.map (fun row => row.1.val) = [22, 23] := by
  obtain ⟨rows, retired, count, sites⟩ := checkDemand ready.frame.image ready.frame.running ready.atLoop
  have filled : (s.readReg64 .x21).toNat ≤ (s.readReg64 .x25).toNat ↔ output.size = origin.length := by
    rw [ready.wanted, ready.produced]
    have := ready.outputRange
    omega
  exact ⟨rows, retired, count, by simp [demandTest, State.setPC, filled], sites⟩

structure HeaderBytes (s : Invocation) (pos : Nat) (type low middle high : UInt8) : Prop where
  typeByte : ∀ h : pos < s.bytes.size, s.bytes[pos]'h = type
  lowByte : ∀ h : pos + 1 < s.bytes.size, s.bytes[pos + 1]'h = low
  middleByte : ∀ h : pos + 2 < s.bytes.size, s.bytes[pos + 2]'h = middle
  highByte : ∀ h : pos + 3 < s.bytes.size, s.bytes[pos + 3]'h = high

theorem liveChunkHeader {origin : Invocation} {s : State} {pos : Nat} {tag low middle high : UInt8}
    (entry : Entry origin) (memory : MemoryFrame origin s.mem)
    (addressEq : headerAddress s = origin.data + BitVec.ofNat 64 pos) (fits : pos + 4 ≤ origin.bytes.size)
    (bytes : HeaderBytes origin pos tag low middle high) :
    s.mem.canRead (headerAddress s) 4 = true ∧
      s.mem.read32 (headerAddress s) = packedHeader tag low middle high := by
  have dataValid := entry.valid (dataRegion origin) (by simp [borrowedRegions])
  have window := containsOffset dataValid (i := pos) (width := 4) fits (by decide)
  have memRead := memory.readGrant entry (region := dataRegion origin) (by simp [borrowedRegions]) _ _ (by decide) window
  have read (i : Nat) (small : i < 4) :
      s.mem.read8 (origin.data + BitVec.ofNat 64 pos + BitVec.ofNat 64 i) =
        (origin.bytes[pos + i]'(by omega)).toBitVec := by
    have cell := regionLane dataValid window small
    have stable := memory.borrowed entry (region := dataRegion origin) (by simp [borrowedRegions]) cell
    change s.mem.cells (origin.data + BitVec.ofNat 64 pos + BitVec.ofNat 64 i) =
      origin.cpu.mem.cells (origin.data + BitVec.ofNat 64 pos + BitVec.ofNat 64 i) at stable
    rw [Memory.read8, stable, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact entry.stream (pos + i) (by omega)
  have a := read 0 (by decide)
  have b := read 1 (by decide)
  have c := read 2 (by decide)
  have d := read 3 (by decide)
  rw [addressEq]
  refine ⟨memRead, headerRead _ _ _ _ _ _ ?_ ?_ ?_ ?_⟩
  · simpa only [Nat.add_zero, BitVec.add_zero, bytes.typeByte] using a
  · rw [bytes.lowByte] at b
    exact b
  · rw [bytes.middleByte] at c
    exact c
  · rw [bytes.highByte] at d
    exact d

def headerChecked (base : Addr) (s : State) : State := headerRoomTest base (demandTest base s)

theorem headerCheckedRegisters (base : Addr) (s : State) :
    SameLoopRegisters (headerChecked base s) s := by
  intro i lo hi
  have notTemp : i ≠ 9#5 := by intro equal; subst i; contradiction
  simp [headerChecked, headerRoomTest, remainingInput, demandTest, subtractFlags, State.setPC,
    State.advancePC, State.setPState, State.writeReg64, loopRegisters, RegFile.write, notTemp]

theorem loopHeaderGate {origin : Invocation} {s : State} {used : Nat} {bytes : ByteArray}
    (ready : LoopReady origin s used bytes) (need : bytes.size < origin.length) :
    ∃ rows, WrapperSteps origin.code rows s (headerChecked origin.code s) ∧ rows.length = 5 ∧
      (headerChecked origin.code s).pc = origin.code + (if origin.bytes.size - used < 4 then 536#64 else 108#64) ∧
      rows.map (fun row => row.1.val) = [22, 23, 24, 25, 26] := by
  obtain ⟨rows, first, n, branch, demandSites⟩ := demandBranch ready
  let live := demandTest origin.code s
  have missing : bytes.size ≠ origin.length := by omega
  rw [ite_eq_right missing] at branch
  have fits : (live.readReg64 .x24).toNat ≤ (live.readReg64 .x20).toNat := by
    change (s.readReg64 .x24).toNat ≤ (s.readReg64 .x20).toNat
    rw [ready.index, ready.sourceSize]
    exact ready.inputRange
  obtain ⟨room, next, m, roomSites⟩ := checkHeaderRoom (s := live) ready.frame.image ready.frame.running branch fits
  refine ⟨_, first.append next, by simp [n, m], ?_, ?_⟩
  · have src : (live.readReg64 .x20).toNat = origin.bytes.size := ready.sourceSize
    have pos : (live.readReg64 .x24).toNat = used := ready.index
    change origin.code + (if (live.readReg64 .x20).toNat - (live.readReg64 .x24).toNat < 4
      then 536#64 else 108#64) = _
    rw [src, pos]
  · rw [List.map_append, demandSites, roomSites] <;> rfl

structure RoutedHeader (s final : State) (tag : UInt8) (size : Nat) : Prop where
  memory : final.mem = s.mem
  regs : SameLoopRegisters final s
  stack : final.sp = s.sp
  running : final.status = s.status
  tag : final.readReg32 .x10 = tag.toBitVec.zeroExtend 32
  extent : (final.readReg64 .x28).toNat = size
  vectors : final.vregs = s.vregs

theorem readLoopHeader {origin : Invocation} {s : State} {used : Nat} {output : ByteArray}
    {tag low middle high : UInt8} (entry : Entry origin) (ready : LoopReady origin s used output)
    (need : output.size < origin.length) (fits : used + 4 ≤ origin.bytes.size)
    (bytes : HeaderBytes origin used tag low middle high) :
    ∃ final rows, WrapperSteps origin.code rows s final ∧ rows.length ≤ 18 ∧
      RoutedHeader s final tag (EthLib.Base.ByteOrder.ofLE #v[low, middle, high]) ∧
      final.pc = origin.code + chunkGuardDestination (decide (used = 0)) tag (origin.bytes.size - used - 4)
        (EthLib.Base.ByteOrder.ofLE #v[low, middle, high]) ∧
      NativeTrace rows = sequentialFetch origin.code [22, 23, 24, 25, 26] ++
        (headerReadTrace origin.code (origin.data + BitVec.ofNat 64 used) ++
          headerDispatchTrace origin.code (decide (used = 0)) tag) := by
  obtain ⟨gate, first, count, branch, gateSites⟩ := loopHeaderGate ready need
  have gateTrace := nativeTraceOfSites first gateSites (by decide +kernel)
  let read := headerChecked origin.code s
  have whole : ¬origin.bytes.size - used < 4 := by omega
  rw [ite_eq_right whole] at branch
  have kept := headerCheckedRegisters origin.code s
  have source : read.readReg64 .x19 = origin.data := (kept 19 (by decide) (by decide)).trans ready.input
  have size : (read.readReg64 .x20).toNat = origin.bytes.size :=
    (congrArg (fun value : Addr => value.toNat) (kept 20 (by decide) (by decide))).trans ready.sourceSize
  have index : (read.readReg64 .x24).toNat = used :=
    (congrArg (fun value : Addr => value.toNat) (kept 24 (by decide) (by decide))).trans ready.index
  have flag : read.readReg64 .x26 = if used = 0 then 1#64 else 0#64 :=
    (kept 26 (by decide) (by decide)).trans ready.first
  have fit := (read.readReg64 .x24).isLt
  have rel : read.readReg64 .x24 = BitVec.ofNat 64 used := by
    apply BitVec.eq_of_toNat_eq
    rw [index, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : used < 2 ^ 64)]
  have lookup : headerAddress read = origin.data + BitVec.ofNat 64 used := by rw [headerAddress, source, rel]
  obtain ⟨wide, word⟩ := liveChunkHeader entry (s := read) ready.memory lookup fits bytes
  have enough : (read.readReg64 .x24).toNat + 4 ≤ (read.readReg64 .x20).toNat := by rwa [index, size]
  obtain ⟨rows, final, second, count2, parsed, branch, routed⟩ :=
    routeChunkHeader (s := read) ready.frame.image ready.frame.running branch wide word enough
  have normalized : (read.readReg64 .x26 != (0 : Addr)) = (decide (used = 0)) := by
    rw [flag]
    by_cases h : used = 0 <;> simp [h]
  refine ⟨final, _, first.append second, by simp [count]; omega,
    ⟨parsed.memory, fun i lo hi => (parsed.live i lo hi).trans (kept i lo hi), parsed.stack,
      parsed.status, parsed.tag, parsed.size, parsed.vectors⟩, ?_, ?_⟩
  · rwa [normalized, index, size] at branch
  · simp only [NativeTrace, List.flatMap_append] at gateTrace routed ⊢
    rw [gateTrace, routed, lookup, normalized]

end Snappy.FrameUncompress.ARM64

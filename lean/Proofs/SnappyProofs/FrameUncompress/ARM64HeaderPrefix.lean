import SnappyProofs.FrameUncompress.ARM64HeaderFetch
import SnappyProofs.FrameUncompress.ARM64TagDispatch
import SnappyProofs.FrameUncompress.ARM64ChunkBounds

namespace Snappy.FrameUncompress.ARM64

open Arm64

set_option maxRecDepth 25000
set_option maxHeartbeats 6000000

def chunkGuardDestination (first : Bool) (tag : UInt8) (remaining size : Nat) : Addr :=
  if first && tag != 255 then 504
  else if 2 ≤ tag.toNat ∧ tag.toNat < 128 then 512
  else if remaining < size then 536
  else 160

def loopRegisters (s : State) : BitVec 5 → Addr := fun i => s.regs.regs i

def SameLoopRegisters (current origin : State) : Prop :=
  ∀ i : BitVec 5, 19 ≤ i.toNat → i.toNat ≤ 27 → loopRegisters current i = loopRegisters origin i

structure HeaderView (initial final : State) (tag : UInt8) (size : Nat) : Prop where
  memory : final.mem = initial.mem
  stack : final.sp = initial.sp
  status : final.status = initial.status
  live : SameLoopRegisters final initial
  tag : final.readReg32 .x10 = tag.toBitVec.zeroExtend 32
  size : (final.readReg64 .x28).toNat = size
  vectors : final.vregs = initial.vregs

private theorem registersAvoidTemporaries (i : BitVec 5) (low : 19 ≤ i.toNat) (high : i.toNat ≤ 27) :
    i ≠ 9#5 ∧ i ≠ 10#5 ∧ i ≠ 11#5 ∧ i ≠ 28#5 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> (intro same; subst i; contradiction)

private theorem parsedView {s : State} {tag low middle high : UInt8}
    (word : s.mem.read32 (headerAddress s) = packedHeader tag low middle high) :
    HeaderView s (parsedHeader s) tag (EthLib.Base.ByteOrder.ofLE #v[low, middle, high]) := by
  obtain ⟨kind, size⟩ := parsedFields word
  refine ⟨rfl, rfl, rfl, ?_, ?_, size, rfl⟩
  · intro i lo hi
    obtain ⟨r9, r10, _, r28⟩ := registersAvoidTemporaries i lo hi
    simp [loopRegisters, parsedHeader, lengthExtracted, typeExtracted, headerLoaded, RegFile.write, r9, r10, r28]
  · apply BitVec.eq_of_toNat_eq
    have reduced : ((parsedHeader s).readReg32 .x10).toNat =
        ((parsedHeader s).readReg64 .x10).toNat % 2 ^ 32 := by
      simp only [State.readReg32, State.readReg64, BitVec.truncate, BitVec.toNat_setWidth, RegFile.read]
    rw [reduced, kind, BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth_of_le (by decide : 8 ≤ 32),
      UInt8.toNat_toBitVec, Nat.mod_eq_of_lt (by have := tag.toBitVec.isLt; simp at this; omega)]

private theorem tagEq255 (tag : UInt8) : tag.toBitVec.zeroExtend 32 = 255#32 ↔ tag = 255 := by
  constructor
  · intro same
    have numeric := congrArg (fun n : BitVec 32 => n.toNat) same
    rw [BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth_of_le (by decide : 8 ≤ 32)] at numeric
    exact UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq numeric)
  · intro same
    subst tag
    rfl

private theorem firstView {base : Addr} {s current : State} {tag : UInt8} {size : Nat}
    (view : HeaderView s current tag size) :
    HeaderView s (initialType base current) tag size := by
  rcases view with ⟨memory, stack, status, live, value, extent, vectors⟩
  by_cases later : current.readReg64 .x26 = 0#64
  · simpa only [initialType, ite_eq_left later] using
      (show HeaderView s (current.setPC (base + 132#64)) tag size from
        ⟨memory, stack, status, live, value, extent, vectors⟩)
  · simpa only [initialType, ite_eq_right later] using
      (show HeaderView s ((compareWord current.advancePC .x10 255#32).setPC
          (base + if current.readReg32 .x10 = 255#32 then 132#64 else 504#64)) tag size from
        ⟨memory, stack, status, live, value, extent, vectors⟩)

private theorem reservedView {base : Addr} {s current : State} {tag : UInt8} {size : Nat}
    (view : HeaderView s current tag size) :
    HeaderView s (reservedType base current) tag size := by
  rcases view with ⟨memory, stack, status, live, value, extent, vectors⟩
  refine ⟨memory, stack, status, ?_, value, extent, vectors⟩
  intro i lo hi
  obtain ⟨_, _, scratch, _⟩ := registersAvoidTemporaries i lo hi
  have same := live i lo hi
  change current.regs.regs i = s.regs.regs i at same
  simpa [reservedType, compareWord, State.setPC, State.advancePC, State.setPState,
    State.writeReg, State.writeReg64, RegFile.write, scratch, loopRegisters] using same

private theorem boundsView {base : Addr} {s current : State} {tag : UInt8} {size : Nat}
    (view : HeaderView s current tag size) :
    HeaderView s (bodyRoomTest base current) tag size := by
  rcases view with ⟨memory, stack, status, live, value, extent, vectors⟩
  refine ⟨memory, stack, status, ?_, value, extent, vectors⟩
  intro i lo hi
  obtain ⟨scratch, _, _, _⟩ := registersAvoidTemporaries i lo hi
  have same := live i lo hi
  change current.regs.regs i = s.regs.regs i at same
  simpa [bodyRoomTest, bodyRemaining, remainingInput, subtractFlags, State.setPC,
    State.advancePC, State.setPState, State.writeReg64, RegFile.write, scratch, loopRegisters] using same

def headerDispatchTrace (base : Addr) (first : Bool) (tag : UInt8) : List Snappy.UncompressBlock.ARM64.Access :=
  sequentialFetch base (if first then [30, 31, 32] else [30]) ++
    if first = true ∧ tag ≠ 255 then [] else sequentialFetch base [33, 34, 35] ++
      if 2 ≤ tag.toNat ∧ tag.toNat < 128 then [] else sequentialFetch base [36, 37, 38, 39]

theorem routeChunkHeader {base : Addr} {s : State} {tag low middle high : UInt8}
    (image : Loaded base s.mem) (running : s.status = .Running) (pc : s.pc = base + 108#64)
    (readable : s.mem.canRead (headerAddress s) 4 = true)
    (word : s.mem.read32 (headerAddress s) = packedHeader tag low middle high)
    (fits : (s.readReg64 .x24).toNat + 4 ≤ (s.readReg64 .x20).toNat) :
    ∃ rows final, WrapperSteps base rows s final ∧ rows.length ≤ 13 ∧
      HeaderView s final tag (EthLib.Base.ByteOrder.ofLE #v[low, middle, high]) ∧
      final.pc = base + chunkGuardDestination (s.readReg64 .x26 != 0) tag
        ((s.readReg64 .x20).toNat - (s.readReg64 .x24).toNat - 4)
        (EthLib.Base.ByteOrder.ofLE #v[low, middle, high]) ∧
      NativeTrace rows = headerReadTrace base (headerAddress s) ++
        headerDispatchTrace base (s.readReg64 .x26 != 0) tag := by
  let size := EthLib.Base.ByteOrder.ofLE #v[low, middle, high]
  let parsed := parsedHeader s
  have fields : HeaderView s parsed tag size := parsedView word
  have readPath := readChunkHeader image running pc readable
  have readCount : (readHeaderRows s).length = 3 := rfl
  have reads := headerReadTraceActual readPath
  have atType : parsed.pc = base + 120#64 := by
    simp [parsed, parsedHeader, lengthExtracted, typeExtracted, headerLoaded, pc, BitVec.add_assoc]
  obtain ⟨guard, firstPath, firstCount, firstSites⟩ := checkInitialType (s := parsed) image running atType
  let first := initialType base parsed
  have r26 : parsed.readReg64 .x26 = s.readReg64 .x26 := fields.live 26 (by decide) (by decide)
  have checkedFirst : NativeTrace guard = sequentialFetch base (if s.readReg64 .x26 != 0 then [30, 31, 32] else [30]) := by
    rw [r26] at firstSites
    by_cases later : s.readReg64 .x26 = 0#64
    · have listed : guard.map (fun row => row.1.val) = [30] := by simpa only [ite_eq_left later] using firstSites
      simpa [later] using nativeTraceOfSites firstPath listed (by decide +kernel)
    · have listed : guard.map (fun row => row.1.val) = [30, 31, 32] := by simpa only [ite_eq_right later] using firstSites
      simpa [later] using nativeTraceOfSites firstPath listed (by decide +kernel)
  have firstView : HeaderView s first tag size := firstView fields
  by_cases identifier : s.readReg64 .x26 ≠ 0#64 ∧ tag ≠ 255
  · have later : parsed.readReg64 .x26 ≠ 0#64 := by rw [r26]; exact identifier.1
    have other : parsed.readReg32 .x10 ≠ 255#32 := by
      rw [fields.tag]
      exact fun matched => identifier.2 ((tagEq255 tag).mp matched)
    refine ⟨_, first, readPath.append firstPath, by simp only [List.length_append, readCount]; omega,
      firstView, ?_, ?_⟩
    · simp [first, initialType, later, other, chunkGuardDestination, identifier, State.setPC]
    · simp only [NativeTrace, List.flatMap_append] at reads checkedFirst ⊢
      rw [reads, checkedFirst]
      simp [headerDispatchTrace, identifier.1, identifier.2]
  · have atReserved : first.pc = base + 132#64 := by
      by_cases later : parsed.readReg64 .x26 = 0#64
      · simp [first, initialType, later, State.setPC]
      · have identifierTag : tag = 255 := by
          by_cases equal : tag = 255
          · exact equal
          · exact False.elim (identifier ⟨by rwa [r26] at later, equal⟩)
        have value : parsed.readReg32 .x10 = 255#32 := fields.tag.trans ((tagEq255 tag).mpr identifierTag)
        simp [first, initialType, later, value, State.setPC]
    obtain ⟨checked, reservedPath, reservedCount, reservedSites⟩ := checkReservedType (s := first) (firstView.memory.symm ▸ image)
      (firstView.status.trans running) atReserved
    have reservedTrace := nativeTraceOfSites reservedPath reservedSites (by decide +kernel)
    let reserved := reservedType base first
    have reservedView : HeaderView s reserved tag size := reservedView firstView
    have numeric : (first.readReg32 .x10).toNat = tag.toNat := by
      rw [firstView.tag, BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth_of_le (by decide : 8 ≤ 32),
        UInt8.toNat_toBitVec]
    by_cases rejected : 2 ≤ tag.toNat ∧ tag.toNat < 128
    · refine ⟨_, reserved, readPath.append (firstPath.append reservedPath), ?_, reservedView, ?_, ?_⟩
      · simp only [List.length_append, readCount, reservedCount]; omega
      · simp [reserved, reservedType, numeric, rejected, chunkGuardDestination, identifier, State.setPC]
      · simp only [NativeTrace, List.flatMap_append] at reads checkedFirst reservedTrace ⊢
        rw [reads, checkedFirst, reservedTrace]
        simp [headerDispatchTrace, identifier, rejected]
    · have atBounds : reserved.pc = base + 144#64 := by
        simp [reserved, reservedType, numeric, rejected, State.setPC]
      have position : reserved.readReg64 .x24 = s.readReg64 .x24 := reservedView.live 24 (by decide) (by decide)
      have total : reserved.readReg64 .x20 = s.readReg64 .x20 := reservedView.live 20 (by decide) (by decide)
      obtain ⟨last, boundPath, boundCount, boundsSites⟩ := checkBodyRoom (s := reserved) (reservedView.memory.symm ▸ image)
        (reservedView.status.trans running) atBounds
        (by rw [position, total]; exact fits)
      let ready := bodyRoomTest base reserved
      have boundsTrace := nativeTraceOfSites boundPath boundsSites (by decide +kernel)
      refine ⟨_, ready, readPath.append (firstPath.append (reservedPath.append boundPath)), ?_,
        boundsView reservedView, ?_, ?_⟩
      · simp only [List.length_append, readCount, reservedCount, boundCount]; omega
      · simp [ready, bodyRoomTest, position, total, reservedView.size, chunkGuardDestination,
          identifier, rejected, State.setPC, size]
      · simp only [NativeTrace, List.flatMap_append] at reads checkedFirst reservedTrace boundsTrace ⊢
        rw [reads, checkedFirst, reservedTrace, boundsTrace]
        simp [headerDispatchTrace, identifier, rejected]

end Snappy.FrameUncompress.ARM64

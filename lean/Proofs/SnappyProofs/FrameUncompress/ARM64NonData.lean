import SnappyProofs.FrameUncompress.ARM64IdentifierChunk
import SnappyProofs.FrameUncompress.ARM64DispatchBody
import SnappyProofs.FrameUncompress.EthLibFrame

namespace Snappy.FrameUncompress.ARM64

open Arm64 SnappyReference EthLib.Networking.Snappy
open Snappy.ReadLength.ARM64 (containsOffset)
open Snappy.UncompressBlock.ARM64 (Access)

set_option maxRecDepth 24000
set_option maxHeartbeats 6800000

theorem bodyTail {origin : Invocation} {used size : Nat} {rest : List UInt8}
    (suffix : rest = (remainingBytes origin used).drop 4) :
    rest.drop size = remainingBytes origin (used + (4 + size)) := by
  rw [suffix]
  simp only [remainingBytes, List.drop_drop]
  congr 1
  omega

theorem bodyExtent {origin : Invocation} {used size : Nat} {rest : List UInt8}
    (fits : used + 4 + size ≤ origin.bytes.size)
    (suffix : rest = (remainingBytes origin used).drop 4) :
    (rest.take size).length = size := by
  rw [suffix, List.length_take, List.length_drop, remainingBytesSize]
  apply Nat.min_eq_left
  omega

theorem checkedLoopFailure {origin : Invocation} {s : State} {used : Nat} {out : ByteArray}
    (ready : LoopReady origin (s.setPC (origin.code + 88#64)) used out)
    (why : Refusal) (site : s.pc = refusalAddress origin.code why) (valid : why ≠ .tooLarge) :
    LoopFailure origin s why := by
  have frame := ready.frame
  exact ⟨⟨frame.image, frame.running, frame.saved, frame.frame, frame.aligned, frame.readable, frame.vectors⟩,
    ready.memory, site, valid, ready.capacity⟩

private theorem nonDataLength {tag : UInt8} (high : 128 ≤ tag.toNat) (body : List UInt8) :
    readDataLength tag body = .ok 0 := by
  have c : tag ≠ compressedType := by
    intro h
    rw [h] at high
    exact (by decide : ¬128 ≤ compressedType.toNat) high
  have r : tag ≠ uncompressedType := by
    intro h
    rw [h] at high
    exact (by decide : ¬128 ≤ uncompressedType.toNat) high
  simp [readDataLength, c, r]

private theorem nonDataBody {tag : UInt8} (high : 128 ≤ tag.toNat) (need size : Nat) (rest : List UInt8) :
    nextBody need tag size rest =
      ((decodeChunk tag (rest.take size)).mapError frameRefusal).map
        (fun decoded => ⟨0, decoded, 4 + size, rest.drop size⟩) := by
  have range : ¬maxChunkLength < 0 := by omega
  have quota : ¬need < 0 := by omega
  simp only [nextBody, nonDataLength high, Except.bind, range, quota, ite_false]

theorem skipBody {origin : Invocation} {s : State} {used size : Nat} {out : ByteArray}
    {tag : UInt8} {rest : List UInt8} (entry : Entry origin)
    (head : CheckedHeader origin s used out tag size)
    (above : 1 < tag.toNat) (different : tag ≠ streamIdentifierType)
    (suffix : rest = (remainingBytes origin used).drop 4) :
    ∃ final count trace, ActualPath origin count trace s final ∧ (∀ earlier, Owned origin earlier trace) ∧
      trace = sequentialFetch origin.code [40, 41, 42, 43, 44, 45, 113, 114, 115, 116] ∧
      BodyPost origin final used out size count (nextBody (LoopNeed origin out) tag size rest) := by
  have goodType := head.acceptedType
  have high : 128 ≤ tag.toNat := by omega
  have tagNat : (s.readReg32 .x10).toNat = tag.toNat := by
    rw [head.tagValue, BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth_of_le (by decide : 8 ≤ 32),
      UInt8.toNat_toBitVec]
  have larger : 1 < (s.readReg32 .x10).toNat := tagNat ▸ above
  have notIdentifier : s.readReg32 .x10 ≠ 255#32 := by
    intro eq
    rw [eq] at tagNat
    apply different
    exact UInt8.toNat_inj.mp tagNat.symm
  obtain ⟨final, count, trace, path, cost, ready, owned, scheduled⟩ :=
    skipFramedChunk (s := s) entry head.loop head.atBody notIdentifier larger head.extent head.fits
  rw [nonDataBody high, Snappy.FrameUncompress.decodeSkippableBody high different]
  refine ⟨final, count, trace, path, owned, scheduled, by omega, rfl, bodyTail suffix, rfl, ?_⟩
  change LoopReady origin final (used + (4 + size)) (out ++ ByteArray.empty)
  rw [ByteArray.append_empty, ← Nat.add_assoc]
  exact ready

private theorem identifierSlice {origin : Invocation} {used : Nat} {rest : List UInt8}
    (fits : used + 4 + 6 ≤ origin.bytes.size)
    (suffix : rest = (remainingBytes origin used).drop 4) :
    rest.take 6 = [origin.bytes[used + 4]'(by omega), origin.bytes[used + 4 + 1]'(by omega),
      origin.bytes[used + 4 + 2]'(by omega), origin.bytes[used + 4 + 3]'(by omega),
      origin.bytes[used + 4 + 4]'(by omega), origin.bytes[used + 4 + 5]'(by omega)] := by
  have extent : (rest.take 6).length = 6 := bodyExtent fits suffix
  apply List.ext_getElem
  · exact extent
  · intro i inside rhs
    have range : i < 6 := by omega
    have same : (rest.take 6)[i]'inside = origin.bytes[used + 4 + i]'(by omega) := by
      simp only [suffix, remainingBytes, EthLib.Base.toList_eq_data_toList, List.getElem_take, List.getElem_drop,
        Array.getElem_toList, Nat.add_assoc]
      rfl
    rw [same]
    have slots : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by omega
    rcases slots with h | h | h | h | h | h <;> subst i <;> rfl

private theorem identifierGrants {origin : Invocation} {s : State} {used size : Nat} {out : ByteArray}
    (entry : Entry origin) (body : BodyAt origin s used out streamIdentifierType size)
    {rows : List Row} (observed : NativeTrace rows =
      identifierTrace origin.code (s.readReg64 .x12) (s.readReg64 .x28) (identifierLow s)) :
    NativeGrants origin rows := by
  unfold NativeGrants
  rw [observed, identifierTrace]
  apply (DataGrants.fetch _ _).append
  by_cases sizeSix : s.readReg64 .x28 = 6#64
  · rw [ite_eq_left sizeSix]
    have sizeEq : size = 6 := body.length.symm.trans (congrArg BitVec.toNat sizeSix)
    have h := body.fits
    have valid := entry.valid (dataRegion origin) (by simp [borrowedRegions])
    have lower : (dataRegion origin).contains ⟨s.readReg64 .x12, 4⟩ := by
      rw [body.address]
      exact containsOffset valid (i := used + 4) (by change used + 4 + 4 ≤ origin.bytes.size; omega) (by decide)
    have upper : (dataRegion origin).contains ⟨s.readReg64 .x12 + 4#64, 2⟩ := by
      rw [body.address, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact containsOffset valid (i := used + 4 + 4) (by change used + 4 + 4 + 2 ≤ origin.bytes.size; omega) (by decide)
    have readings (address : Addr) (width : Nat) (fits : (dataRegion origin).contains ⟨address, width⟩) :
        DataGrants origin [⟨.read, address, width⟩] := by
      intro event member
      obtain rfl := List.mem_singleton.mp member
      constructor
      · intro _
        exact .inl ⟨dataRegion origin, by simp [borrowedRegions], fits⟩
      · intro impossible
        cases impossible
    apply DataGrants.append
    · unfold identifierLowTrace
      exact ((((DataGrants.fetch _ _).append (readings _ _ lower)).append (DataGrants.fetch _ _)).append
        (readings _ _ upper)).append (DataGrants.fetch _ _)
    · split
      · exact DataGrants.fetch _ _
      · intro a impossible
        cases impossible
  · rw [ite_eq_right sizeSix]
    intro a impossible
    cases impossible

def identifierBodySchedule (origin : Invocation) (used size : Nat) (rest : List UInt8) : List Access :=
  sequentialFetch origin.code [40, 41, 42, 43] ++
    (identifierTrace origin.code (origin.data + BitVec.ofNat 64 (used + 4)) (BitVec.ofNat 64 size) (bodyDigest rest) ++
      if rest.take size = streamIdentifier.drop 4 then sequentialFetch origin.code [113, 114, 115, 116] else [])

theorem identifierBodySchedulePublic {l r : Invocation} (same : PublicEq l r) (used size : Nat) (rest : List UInt8) :
    identifierBodySchedule l used size rest = identifierBodySchedule r used size rest := by
  simp only [identifierBodySchedule, same.code, same.data]

theorem identifierBody {origin : Invocation} {s : State} {used size : Nat} {out : ByteArray}
    {rest : List UInt8} (entry : Entry origin)
    (head : CheckedHeader origin s used out streamIdentifierType size)
    (suffix : rest = (remainingBytes origin used).drop 4) :
    ∃ final count trace, ActualPath origin count trace s final ∧ (∀ earlier, Owned origin earlier trace) ∧
      trace = identifierBodySchedule origin used size rest ∧
      BodyPost origin final used out size count
        (nextBody (LoopNeed origin out) streamIdentifierType size rest) := by
  obtain ⟨mid, n, trace, first, before, body, firstOwned, firstTrace⟩ := dispatchBody entry head
  have start : mid.pc = origin.code + 408#64 := by
    simpa only [show streamIdentifierType = 255 from rfl, ite_true] using body.atPC
  have lengthSix : mid.readReg64 .x28 = 6#64 ↔ size = 6 := by
    constructor
    · intro eq
      have extent := body.length
      rw [eq] at extent
      exact extent.symm
    · intro eq
      apply BitVec.eq_of_toNat_eq
      exact body.length.trans eq
  have read : mid.readReg64 .x28 = 6#64 → mid.mem.canRead (mid.readReg64 .x12) 4 = true ∧
      mid.mem.canRead (mid.readReg64 .x12 + 4#64) 2 = true := by
    intro six
    have size6 := lengthSix.mp six
    exact identifierInputWidths entry body.ready.memory body.address (by have := body.fits; omega)
  obtain ⟨rows, final, checked, limit, _, pc, canonical, observed⟩ :=
    validateIdentifier (s := mid) body.ready.frame.image body.ready.frame.running start read
  have sizeWord : mid.readReg64 .x28 = BitVec.ofNat 64 size := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat, ← body.length, Nat.mod_eq_of_lt (mid.readReg64 .x28).isLt]
  have selectedTrace : NativeTrace rows =
      identifierTrace origin.code (origin.data + BitVec.ofNat 64 (used + 4)) (BitVec.ofNat 64 size) (bodyDigest rest) := by
    rw [observed, body.address]
    by_cases six : size = 6
    · have available : used + 4 + 6 ≤ origin.bytes.size := by have := body.fits; omega
      have digits : (rest.take size).take 4 = [origin.bytes[used + 4]'(by omega), origin.bytes[used + 4 + 1]'(by omega),
          origin.bytes[used + 4 + 2]'(by omega), origin.bytes[used + 4 + 3]'(by omega)] := by
        rw [six, identifierSlice available suffix] <;> rfl
      have low := identifierLowBytes (s := mid) entry body.ready.memory body.address (by omega)
      rw [sizeWord, low, bodyDigestFields (by omega) digits]
    · simp only [identifierTrace, ← sizeWord, ite_eq_right (fun h => six (lengthSix.mp h))]
  have sortedTrace : trace = sequentialFetch origin.code [40, 41, 42, 43] := by
    simpa only [ite_eq_left (show streamIdentifierType = 255 from rfl)] using firstTrace
  subst final
  let last := identifierChecked origin.code mid
  have state := identifierCheckedView origin.code mid
  have continued : LoopReady origin (last.setPC (origin.code + 88#64)) used out :=
    body.ready.readOnly (after := last) state.memory state.stack state.running state.vectors state.register
  have wordMatches : (mid.readReg64 .x28 = 6#64 ∧ identifierLow mid = 0x50614e73#32 ∧ identifierHigh mid = 0x5970#16) ↔
      rest.take size = streamIdentifier.drop 4 := by
    have extent := bodyExtent head.fits suffix
    have idSize : (streamIdentifier.drop 4).length = 6 := by decide
    by_cases six : size = 6
    · have available : used + 4 + 6 ≤ origin.bytes.size := by have := body.fits; omega
      have words := identifierPhysical entry body.ready.memory body.address available
      rw [six, identifierSlice available suffix]
      exact ⟨fun h => words.mp h.2, fun h => ⟨lengthSix.mpr six, words.mpr h⟩⟩
    · constructor
      · exact fun h => False.elim (six (lengthSix.mp h.1))
      · intro h
        rw [h, idSize] at extent
        exact False.elim (six extent.symm)
  have checkedPath := first.append (wrapperNativePath entry checked)
  have checkedOwned (earlier : List Access) :=
    (firstOwned earlier).join (nativeGrantsOwned entry checked (identifierGrants entry body observed) (earlier ++ trace))
  rw [nonDataBody (by decide : 128 ≤ streamIdentifierType.toNat), Snappy.FrameUncompress.decodeIdentifierBody]
  by_cases same : rest.take size = streamIdentifier.drop 4
  · rw [ite_eq_left same]
    have next : last.pc = origin.code + 452#64 := by rw [ite_eq_left (wordMatches.mpr same)] at pc; exact pc
    have extent := (congrArg (fun a : Addr => a.toNat) state.bodySize).trans body.length
    obtain ⟨more, nextPath, ready, nextOwned, nextTrace⟩ := advanceLoop (s := last) entry continued next extent body.fits
    refine ⟨_, _, _, checkedPath.append nextPath, (fun earlier => (checkedOwned earlier).join (nextOwned _)),
      ?_, by omega, rfl, bodyTail suffix, rfl, ?_⟩
    · rw [identifierBodySchedule, ite_eq_left same, sortedTrace, selectedTrace, nextTrace, List.append_assoc]
    change LoopReady origin (advanced origin.code last) (used + (4 + size)) (out ++ ByteArray.empty)
    rw [ByteArray.append_empty, ← Nat.add_assoc]
    exact ready
  · rw [ite_eq_right same]
    have bad : ¬(mid.readReg64 .x28 = 6#64 ∧ identifierLow mid = 0x50614e73#32 ∧
        identifierHigh mid = 0x5970#16) := fun yes => same (wordMatches.mp yes)
    have exit : last.pc = refusalAddress origin.code .streamIdentifier := by
      rw [ite_eq_right bad] at pc
      exact pc
    exact ⟨last, _, _, checkedPath, checkedOwned,
      by rw [identifierBodySchedule, ite_eq_right same, List.append_nil, sortedTrace, selectedTrace],
      by omega, checkedLoopFailure continued .streamIdentifier exit (by decide)⟩

end Snappy.FrameUncompress.ARM64

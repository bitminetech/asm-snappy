import SnappyProofs.FrameUncompress.X86_64CompressedGuardTrace
import SnappyProofs.FrameUncompress.X86_64CompressedLimits
import SnappyProofs.FrameUncompress.X86_64CompressedDecode

namespace Snappy.FrameUncompress.X86_64

open X86 SnappyReference EthLib.Networking.Snappy
open Snappy.ReadLength.X86_64 (Access Region)
open Snappy.GetUncompressedLength.X86_64 (WordDisjoint readOtherWord readSize_writeSize_q containsTrans)

def compressedDestination (p : Placement) (produced : Nat) : Val :=
  p.output + 24#64 + BitVec.ofNat 64 produced

def compressedPayload (need : Nat) (encoded : List UInt8) : Except Refusal ByteArray := do
  let (declared, elements) ← (readPreamble encoded).mapError (fun _ => Refusal.corrupt)
  compressedLimit declared need
  uncompressBlock elements declared

structure CompressedReady (start : Invocation) (s : Cpu) (used : Nat)
    (encoded : List UInt8) (produced need : Nat) : Prop where
  reader : ReaderSetup start s used encoded
  producedWord : s.regs.rbp = BitVec.ofNat 64 produced
  wantedWord : s.regs.r13 = BitVec.ofNat 64 (produced + need)
  outputWord : s.regs.r14 = start.place.output
  wantedFits : produced + need < 2 ^ 64
  writable : start.place.outputBytes.contains (compressedDestination start.place produced) need

structure CompressedResult (start : Invocation) (before after : Cpu) (produced need : Nat)
    (result : Except Refusal ByteArray) : Prop where
  live : after.ms = none
  memory : CellFrame start after.mem
  stack : after.regs.rsp = start.place.frameStart + 8#64
  kept : CompressedRegisters after = CompressedRegisters before
  outside : ∀ a, ¬(⟨start.place.frameStart, 40⟩ : Region).contains a 1 →
    ¬(⟨compressedDestination start.place produced, need⟩ : Region).contains a 1 →
    after.mem.read a = before.mem.read a
  result : match result with
    | .ok bytes => Checksum.Setup start after (compressedDestination start.place produced) bytes
    | .error .chunkLength => after.rip = start.place.code + 526#64
    | .error .tooLong => after.rip = start.place.code + 547#64
    | .error _ => after.rip = start.place.code + 498#64

private theorem headerBounds {encoded : List UInt8} {declared taken : Nat}
    (parsed : readLength encoded = some (declared, taken)) :
    declared < 2 ^ 64 ∧ taken ≤ encoded.length := by
  have header := compressedPreamble parsed
  have consumed : taken = encoded.length - (encoded.drop taken).length := by
    unfold readLength at parsed
    simp only [header, Except.toOption, Option.map_some, Option.some.injEq, Prod.mk.injEq] at parsed
    exact parsed.2.symm
  refine ⟨?_, by omega⟩
  let window := encoded.take preambleMaxLength
  let last := window.findIdx (·.toNat < EthLib.Networking.Encoding.Varint.continuation)
  let length := EthLib.Networking.Encoding.Varint.valueOf (encoded.take (last + 1))
  change (if last < window.length then
    if maxUncompressedLength < length then .error (.preambleTooLarge length)
    else .ok (length, encoded.drop (last + 1))
    else if preambleMaxLength < encoded.length then .error .preambleTooLong
    else .error .preambleTruncated) = (Except.ok (declared, encoded.drop taken) :
      Except SnappyError (Nat × List UInt8)) at header
  by_cases found : last < window.length
  · rw [ite_eq_left found] at header
    by_cases large : maxUncompressedLength < length
    · rw [ite_eq_left large] at header
      contradiction
    · rw [ite_eq_right large] at header
      have n := congrArg Prod.fst (Except.ok.inj header)
      change length = declared at n
      simp only [maxUncompressedLength] at large
      omega
  · rw [ite_eq_right found] at header
    split at header <;> contradiction

private theorem compressedSourceSlice {start : Invocation} (entry : Entry start) {m : Mem}
    (cells : CellFrame start m) {used taken : Nat} {encoded : List UInt8}
    (source : ∀ j b, encoded[j]? = some b →
      ∃ fits : used + j < start.place.bytes.size, start.place.bytes[used + j]'fits = b) :
    ∀ i (inside : i < (encoded.drop taken).length),
      m.read (start.place.data + BitVec.ofNat 64 used + BitVec.ofNat 64 taken + BitVec.ofNat 64 i) =
        ((encoded.drop taken)[i]'inside).toBitVec := by
  intro i inside
  have payload := List.getElem?_eq_getElem inside
  rw [List.getElem?_drop] at payload
  obtain ⟨fits, byte⟩ := source (taken + i) _ payload
  rw [BitVec.add_assoc (start.place.data + BitVec.ofNat 64 used), ← BitVec.ofNat_add, BitVec.add_assoc,
    ← BitVec.ofNat_add, sourceByte entry cells _ fits, byte]

private theorem compressedSourceFits {start : Invocation} (entry : Entry start) {used taken size : Nat}
    (bounds : used + size ≤ start.place.bytes.size) (consumed : taken ≤ size) :
    start.place.framedBytes.contains
      (start.place.data + BitVec.ofNat 64 used + BitVec.ofNat 64 taken) (size - taken) := by
  have area : start.place.framedBytes ∈ start.place.borrowed := by simp [Placement.borrowed]
  have mapped := entry.mapped _ (List.mem_append_left _ (List.mem_append_right _ area))
  change start.place.data.toNat + start.place.bytes.size ≤ 2 ^ 47 at mapped
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  change start.place.data.toNat ≤ (start.place.data + BitVec.ofNat 64 (used + taken)).toNat ∧
    (start.place.data + BitVec.ofNat 64 (used + taken)).toNat + (size - taken) ≤
      start.place.data.toNat + start.place.bytes.size
  rw [BitVec.toNat_add, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : used + taken < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : start.place.data.toNat + (used + taken) < 2 ^ 64)]
  omega

def CompressedSchedule (start : Invocation) (used produced need : Nat)
    (encoded : List UInt8) (trace : List (List Access)) : Prop :=
  let reader := compressedReaderEvents start.place used encoded
  match readLength encoded with
  | none => trace = reader
  | some (declared, taken) =>
    let guards := compressedLimitEvents start.place declared
    if 65536 < declared ∨ need < declared then trace = reader ++ guards
    else ∃ decoded,
      CompressedDecoderSchedule start
        ⟨start.place.data + BitVec.ofNat 64 used + BitVec.ofNat 64 taken, encoded.length - taken⟩
        ⟨compressedDestination start.place produced, declared⟩ (encoded.drop taken) decoded ∧
      trace = reader ++ (guards ++ (blockAdjustEvents start.place ++ decoded))

set_option maxRecDepth 25000 in
set_option maxHeartbeats 14000000 in
theorem replayCompressedDetailed {start : Invocation} (entry : Entry start) {s : Cpu}
    {used produced need : Nat} {encoded : List UInt8}
    (ready : CompressedReady start s used encoded produced need) :
    ∃ final trace, Path start.place.code trace s final ∧ trace.length ≤ 556 * encoded.length + 127 ∧
      CompressedResult start s final produced need (compressedPayload need encoded) ∧
      CompressedSchedule start used produced need encoded trace ∧
      (∀ past, OwnsRows start.place past trace) := by
  obtain ⟨head, preamble, p0, preambleLength, parsed, readerTrace, readerOwned⟩ := replayCompressedReaderDetailed entry ready.reader
  cases lengthInfo : readLength encoded with
  | none =>
    have pc := parsed.result
    rw [lengthInfo] at pc
    obtain ⟨_, missing⟩ := compressedMissing lengthInfo
    refine ⟨head, preamble, p0, by omega,
      ⟨parsed.live, parsed.cells, parsed.stack, parsed.kept, (fun a outside _ => parsed.outside a outside), ?_⟩, ?_, readerOwned⟩
    · simpa [compressedPayload, missing, bind, Except.bind, Except.mapError] using pc
    · simpa [CompressedSchedule, lengthInfo] using readerTrace
  | some pre =>
    obtain ⟨n, taken⟩ := pre
    have result := parsed.result
    rw [lengthInfo] at result
    obtain ⟨startLimit, nWord, takenWord⟩ := result
    obtain ⟨nFits, takenFits⟩ := headerBounds lengthInfo
    have headCount : head.regs.rax.toNat = n := by rw [nWord, BitVec.toNat_ofNat, Nat.mod_eq_of_lt nFits]
    have headMade : head.regs.rbp = BitVec.ofNat 64 produced :=
      (congrArg (fun view => view.2.1) parsed.kept).trans ready.producedWord
    have headWant : head.regs.r13 = BitVec.ofNat 64 (produced + need) :=
      (congrArg (fun view => view.2.2.2.1) parsed.kept).trans ready.wantedWord
    obtain ⟨checked, guard, p1, guardLength, gates, guardTrace⟩ := replayCompressedLimitsDetailed entry startLimit parsed.live
      parsed.cells headCount headMade headWant ready.wantedFits
    have baseSpec := compressedPreamble lengthInfo
    have beforeLimit : compressedPayload need encoded =
        (compressedLimit n need).bind (fun _ => uncompressBlock (encoded.drop taken) n) := by
      simp [compressedPayload, baseSpec, bind, Except.bind, Except.mapError]
    have checkedStack := gates.args.2.2.trans parsed.stack
    have checkedCells := gates.memory.symm ▸ parsed.cells
    have checkedKept := gates.kept.trans parsed.kept
    have checkedOutside (a : Val) (outside : ¬(⟨start.place.frameStart, 40⟩ : Region).contains a 1) :
        checked.mem.read a = s.mem.read a := by rw [gates.memory, parsed.outside a outside]
    have guardedOwned (past : List (List Access)) :
        OwnsRows start.place past (preamble ++ guard) := by
      apply (readerOwned past).append
      rw [guardTrace]
      exact compressedLimitOwned entry _ n
    rw [beforeLimit]
    by_cases over : 65536 < n
    · have pc := gates.pc
      rw [ite_eq_left over] at pc
      refine ⟨checked, _, p0.append p1, by simp only [List.length_append]; omega,
        ⟨gates.live, checkedCells, checkedStack, checkedKept, (fun a outside _ => checkedOutside a outside), ?_⟩, ?_, guardedOwned⟩
      · simpa [compressedLimit, over, Except.bind] using pc
      · simp [CompressedSchedule, lengthInfo, over, readerTrace, guardTrace]
    by_cases short : need < n
    · have pc := gates.pc
      rw [ite_eq_right over, ite_eq_left short] at pc
      refine ⟨checked, _, p0.append p1, by simp only [List.length_append]; omega,
        ⟨gates.live, checkedCells, checkedStack, checkedKept, (fun a outside _ => checkedOutside a outside), ?_⟩, ?_, guardedOwned⟩
      · simpa [compressedLimit, over, short, Except.bind] using pc
      · simp [CompressedSchedule, lengthInfo, short, readerTrace, guardTrace]
    · have pc := gates.pc
      rw [ite_eq_right over, ite_eq_right short] at pc
      obtain ⟨adjusted, p2, shrunk⟩ := replayBlockAdjust entry pc gates.live checkedCells checkedStack
      let src : Region := ⟨start.place.data + BitVec.ofNat 64 used + BitVec.ofNat 64 taken, encoded.length - taken⟩
      let dst : Region := ⟨compressedDestination start.place produced, n⟩
      have aMemory : adjusted.mem = (checked.mem.writeSize .q (start.place.frameStart + 8#64) src.base).writeSize .q
          (start.place.frameStart + 16#64)
          (checked.mem.readSize .q (start.place.frameStart + 16#64) - BitVec.ofNat 64 taken) := by
        rw [shrunk.memory, gates.args.2.1, takenWord]
        have base := parsed.source
        rw [← gates.memory] at base
        rw [base]
      have apart : WordDisjoint (start.place.frameStart + 8#64) (start.place.frameStart + 16#64) :=
        localWordsDisjoint entry (left := 8) (right := 16) (by decide) (by decide) (by decide)
      have srcAddr : adjusted.mem.readSize .q (start.place.frameStart + 8#64) = src.base := by
        rw [aMemory, readOtherWord _ apart, readSize_writeSize_q]
      have srcSize : (adjusted.mem.readSize .q (start.place.frameStart + 16#64)).toNat = src.size := by
        rw [aMemory, readSize_writeSize_q, BitVec.toNat_sub, BitVec.toNat_ofNat, gates.memory, parsed.size]
        have area : start.place.framedBytes ∈ start.place.borrowed := by simp [Placement.borrowed]
        have mapped := entry.borrowedValid area
        have low := mapped.1
        change start.place.data.toNat + start.place.bytes.size ≤ 2 ^ 64 at low
        have inputBound := ready.reader.bound
        have encodedFits : encoded.length < 2 ^ 64 := by
          have exactMap := entry.mapped _ (List.mem_append_left _ (List.mem_append_right _ area))
          change start.place.data.toNat + start.place.bytes.size ≤ 2 ^ 47 at exactMap
          omega
        rw [Nat.mod_eq_of_lt (by omega : taken < 2 ^ 64)]
        have sub : 2 ^ 64 - taken + encoded.length = 2 ^ 64 + (encoded.length - taken) := by omega
        rw [sub, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega : encoded.length - taken < 2 ^ 64)]
      have aKept := shrunk.kept.trans checkedKept
      have aRbp : adjusted.regs.rbp = BitVec.ofNat 64 produced :=
        (congrArg (fun view => view.2.1) aKept).trans ready.producedWord
      have aR14 : adjusted.regs.r14 = start.place.output :=
        (congrArg (fun view => view.2.2.2.2.1) aKept).trans ready.outputWord
      have dir : adjusted.flags.df = false :=
        (congrArg (fun view => view.2.2.2.2.2.2.2.2.2.2.2) aKept).trans ready.reader.direction
      have outputWithin : start.place.outputBytes.contains dst.base dst.size :=
        ⟨ready.writable.1, by have hi := ready.writable.2; change dst.base.toNat + need ≤ _ at hi; change dst.base.toNat + n ≤ _; omega⟩
      have packed : Decoder.Setup start adjusted src dst := ⟨shrunk.pc, shrunk.live, dir, shrunk.cells,
        by rw [shrunk.regs, checkedStack], srcAddr, srcSize,
        by rw [aR14, aRbp]; unfold dst compressedDestination; ac_rfl,
        by rw [shrunk.regs, gates.args.1]; exact headCount,
        compressedSourceFits entry ready.reader.bound takenFits, outputWithin⟩
      have sourceBytes := compressedSourceSlice entry shrunk.cells (taken := taken) ready.reader.source
      obtain ⟨final, decodeTrace, p3, decodeLength, decoded, blockTrace, blockOwned⟩ := replayCompressedDecodeDetailed entry packed
        (by simp [src]) sourceBytes
      have finalOutside (a : Val) (outsideLocal : ¬(⟨start.place.frameStart, 40⟩ : Region).contains a 1)
          (outsideDst : ¬(⟨compressedDestination start.place produced, need⟩ : Region).contains a 1) :
          final.mem.read a = s.mem.read a := by
        rw [decoded.outside a outsideLocal]
        · rw [aMemory, compressedWriteOutside entry _ outsideLocal (offset := 16) (by decide),
            compressedWriteOutside entry _ outsideLocal (offset := 8) (by decide), checkedOutside a outsideLocal]
        · intro inDst
          exact outsideDst ⟨inDst.1, by
            have hi := inDst.2
            change _ ≤ dst.base.toNat + n at hi
            change _ ≤ dst.base.toNat + need
            omega⟩
      simp only [compressedLimit, ite_eq_right over, ite_eq_right short, Except.bind]
      refine ⟨final, _, p0.append (p1.append (p2.append p3)), ?_,
        ⟨decoded.live, decoded.memory, decoded.stack, decoded.kept.trans aKept, finalOutside, ?_⟩, ?_, ?_⟩
      · simp only [List.length_append, blockAdjustEvents, List.length_cons, List.length_nil]
        have suffixLength : (encoded.drop taken).length = encoded.length - taken := List.length_drop
        omega
      · have post := decoded.result
        cases out : uncompressBlock (encoded.drop taken) n with
        | ok bytes => simpa [out, dst] using post
        | error why =>
          have corrupt := compressedDecodeRefusal out
          subst why
          simpa [out, dst] using post

      · simp only [CompressedSchedule, lengthInfo, ite_eq_right (not_or.mpr ⟨over, short⟩)]
        exact ⟨decodeTrace, blockTrace, by rw [readerTrace, guardTrace]⟩
      · intro past
        have sourcePrior (a : Val) (slot : (localSlot start.place 8 16).contains a 1) :
            Written ((past ++ preamble) ++ guard) a := by
          rw [readerTrace]
          exact (compressedReaderHeaderWritten entry slot).after.before
        have adjustedOwned := compressedAdjustmentOwned entry sourcePrior
        have tailOwned := adjustedOwned.append (blockOwned _ (fun a slot => (sourcePrior a slot).before))
        exact (readerOwned past).append ((by
          rw [guardTrace]
          exact compressedLimitOwned entry _ n : OwnsRows start.place (past ++ preamble) guard).append tailOwned)

theorem replayCompressed {start : Invocation} (entry : Entry start) {s : Cpu}
    {used produced need : Nat} {encoded : List UInt8}
    (ready : CompressedReady start s used encoded produced need) :
    ∃ final trace, Path start.place.code trace s final ∧ trace.length ≤ 556 * encoded.length + 127 ∧
      CompressedResult start s final produced need (compressedPayload need encoded) := by
  obtain ⟨final, trace, ran, cost, result, _, _⟩ := replayCompressedDetailed entry ready
  exact ⟨final, trace, ran, cost, result⟩

end Snappy.FrameUncompress.X86_64

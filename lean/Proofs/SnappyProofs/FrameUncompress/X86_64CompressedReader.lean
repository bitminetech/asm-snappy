import SnappyProofs.FrameUncompress.X86_64CompressedOwnership
import SnappyProofs.FrameUncompress.EthLibFrame

namespace Snappy.FrameUncompress.X86_64

open X86 EthLib.Networking.Snappy
open Snappy.ReadLength.X86_64 (Access Region frameView)
open Snappy.GetUncompressedLength.X86_64 (WordDisjoint readOtherWord readSize_writeSize_q)

abbrev CompressedRegisters := Snappy.UncompressBlock.X86_64.preserved

structure CompressedHeader (start : Invocation) (before after : Cpu) (used : Nat)
    (bytes : List UInt8) : Prop where
  live : after.ms = none
  cells : CellFrame start after.mem
  stack : after.regs.rsp = start.place.frameStart + 8#64
  kept : CompressedRegisters after = CompressedRegisters before
  source : after.mem.readSize .q (start.place.frameStart + 8#64) =
    start.place.data + BitVec.ofNat 64 used
  size : (after.mem.readSize .q (start.place.frameStart + 16#64)).toNat = bytes.length
  outside : ∀ a, ¬(⟨start.place.frameStart, 40⟩ : Region).contains a 1 →
    after.mem.read a = before.mem.read a
  result : match SnappyReference.readLength bytes with
    | none => after.rip = start.place.code + 498#64
    | some (declared, taken) => after.rip = start.place.code + 340#64 ∧
      after.regs.rax = BitVec.ofNat 64 declared ∧ after.regs.rcx = BitVec.ofNat 64 taken

theorem compressedPreamble {encoded : List UInt8} {declared taken : Nat}
    (read : SnappyReference.readLength encoded = some (declared, taken)) :
    readPreamble encoded = .ok (declared, encoded.drop taken) := by
  unfold SnappyReference.readLength at read
  cases parsed : readPreamble encoded with
  | error reason => simp [parsed, Except.toOption] at read
  | ok result =>
    obtain ⟨n, bytes⟩ := result
    simp only [parsed, Except.toOption, Option.map_some, Option.some.injEq, Prod.mk.injEq] at read
    obtain ⟨rfl, rfl⟩ := read
    rw [← Snappy.FrameUncompress.remainingPreamble parsed]

theorem compressedMissing {encoded : List UInt8} (read : SnappyReference.readLength encoded = none) :
    ∃ error, readPreamble encoded = .error error := by
  unfold SnappyReference.readLength at read
  cases parsed : readPreamble encoded with
  | error reason => exact ⟨reason, rfl⟩
  | ok result => simp [parsed, Except.toOption] at read

theorem compressedWordInside {start : Invocation} (entry : Entry start) {offset : Nat}
    (fits : offset + 8 ≤ 40) :
    (⟨start.place.frameStart, 40⟩ : Region).contains
      (start.place.frameStart + BitVec.ofNat 64 offset) 8 := by
  have mapped := entry.frameMapped
  change start.place.frameStart.toNat ≤ (start.place.frameStart + BitVec.ofNat 64 offset).toNat ∧
    (start.place.frameStart + BitVec.ofNat 64 offset).toNat + 8 ≤ start.place.frameStart.toNat + 40
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : offset < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : start.place.frameStart.toNat + offset < 2 ^ 64)]
  omega

theorem compressedWriteOutside {start : Invocation} (entry : Entry start) (memory : Mem)
    {a : Val} (outside : ¬(⟨start.place.frameStart, 40⟩ : Region).contains a 1)
    {offset : Nat} (fits : offset + 8 ≤ 40) (value : Val) :
    (memory.writeSize .q (start.place.frameStart + BitVec.ofNat 64 offset) value).read a = memory.read a := by
  have mapped := entry.frameMapped
  exact storeOutside memory (size := .q) (region := ⟨start.place.frameStart, 40⟩)
    (mappedValid (by change start.place.frameStart.toNat + 40 ≤ 2 ^ 47; omega))
    (compressedWordInside entry fits) value outside

private theorem readerKept {before after : Cpu} (abi : frameView after = frameView before) :
    CompressedRegisters after = CompressedRegisters before := by
  exact congrArg (fun view =>
    (view.1, view.2.1, view.2.2.1, view.2.2.2.1, view.2.2.2.2.1, view.2.2.2.2.2.1,
      view.2.2.2.2.2.2.2.2.2.2.2.2.1, view.2.2.2.2.2.2.2.2.2.2.2.2.2,
      view.2.2.2.2.2.2.2.2.2.1, view.2.2.2.2.2.2.2.2.2.2.2.1,
      view.2.2.2.2.2.2.2.2.2.2.1, view.2.2.2.2.2.2.2.2.1)) abi

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 25000 in
theorem replayCompressedReaderDetailed {start : Invocation} (entry : Entry start) {s : Cpu}
    {used : Nat} {bytes : List UInt8} (setup : ReaderSetup start s used bytes) :
    ∃ final trace, Path start.place.code trace s final ∧ trace.length ≤ 98 ∧
      CompressedHeader start s final used bytes ∧
      trace = compressedReaderEvents start.place used bytes ∧
      (∀ past, OwnsRows start.place past trace) := by
  obtain ⟨a, p0, prepared, preparedMem, preparedKept, _⟩ := replayReaderSetupDetailed entry setup
  obtain ⟨b, count, events, ran, spec, footprint, abi, bound, p1⟩ := runReader entry prepared
  simp only [Snappy.ReadLength.X86_64.callReference, readerState] at spec
  have stack : b.cpu.regs.rsp = start.place.frameStart + 8#64 := abi.2.1.trans (by change a.regs.rsp + 8#64 = _; rw [prepared.stack])
  have pc : b.cpu.rip = start.place.code + 321#64 := abi.2.2.trans prepared.continuation
  have initialCells : CellFrame start b.cpu.mem := by
    intro address outside
    have localCover := localOwned entry (offset := 24) (width := 16) (by decide) (by decide)
    have disjoint : ¬(localSlot start.place 24 16).contains address 1 := by
      intro inside
      exact outside ⟨_, by simp [Placement.mutable],
        Snappy.GetUncompressedLength.X86_64.containsTrans localCover inside⟩
    exact (footprint.2 address disjoint).trans (prepared.mem address outside)
  obtain ⟨final, p2, returned⟩ := replayReaderReturn entry pc ran.2.2.2.1 initialCells stack
  have finalStack := (returned.kept .rsp (by decide) (by decide)).trans stack
  have kept := returned.preserved.trans ((readerKept abi.1).trans preparedKept)
  have beforeOutside (address : Val) (outside : ¬(⟨start.place.frameStart, 40⟩ : Region).contains address 1) :
      a.mem.read address = s.mem.read address := by
    rw [preparedMem]
    have last := compressedWriteOutside entry
      ((s.mem.writeSize .q (start.place.frameStart + 8#64) s.regs.rsi).writeSize .q
        (start.place.frameStart + 16#64) s.regs.rdi)
      outside (offset := 0) (by decide) (start.place.code + 321#64)
    change (((s.mem.writeSize .q (start.place.frameStart + 8#64) s.regs.rsi).writeSize .q
      (start.place.frameStart + 16#64) s.regs.rdi).writeSize .q (start.place.frameStart + 0#64)
      (start.place.code + 321#64)).read address = _ at last
    rw [BitVec.add_zero] at last
    rw [last, compressedWriteOutside entry _ outside (offset := 16) (by decide),
      compressedWriteOutside entry _ outside (offset := 8) (by decide)]
  have apart (offset₁ offset₂ : Nat) (first : offset₁ + 8 ≤ 112) (second : offset₂ + 8 ≤ 112)
      (separate : offset₁ + 8 ≤ offset₂ ∨ offset₂ + 8 ≤ offset₁) :
      WordDisjoint (start.place.frameStart + BitVec.ofNat 64 offset₁)
        (start.place.frameStart + BitVec.ofNat 64 offset₂) :=
    localWordsDisjoint entry first second separate
  have source : final.mem.readSize .q (start.place.frameStart + 8#64) =
      start.place.data + BitVec.ofNat 64 used := by
    rw [returned.memory]
    cases parse : SnappyReference.readLength bytes with
    | none => rw [parse] at spec; rw [spec.2]; exact prepared.payload
    | some result =>
      obtain ⟨n, taken⟩ := result
      rw [parse] at spec
      have mem := spec.2
      change b.cpu.mem = (a.mem.writeSize .q (start.place.frameStart + 24#64) (BitVec.ofNat 64 n)).writeSize .q
        (start.place.frameStart + 24#64 + 8#64) (BitVec.ofNat 64 taken) at mem
      rw [mem]
      rw [show start.place.frameStart + 24#64 + 8#64 = start.place.frameStart + 32#64 by bv_omega]
      rw [readOtherWord _ (apart 8 32 (by decide) (by decide) (by decide)),
        readOtherWord _ (apart 8 24 (by decide) (by decide) (by decide))]
      exact prepared.payload
  have size : (final.mem.readSize .q (start.place.frameStart + 16#64)).toNat = bytes.length := by
    rw [returned.memory]
    cases parse : SnappyReference.readLength bytes with
    | none => rw [parse] at spec; rw [spec.2]; exact prepared.length
    | some result =>
      obtain ⟨n, taken⟩ := result
      rw [parse] at spec
      have mem := spec.2
      change b.cpu.mem = (a.mem.writeSize .q (start.place.frameStart + 24#64) (BitVec.ofNat 64 n)).writeSize .q
        (start.place.frameStart + 24#64 + 8#64) (BitVec.ofNat 64 taken) at mem
      rw [mem]
      rw [show start.place.frameStart + 24#64 + 8#64 = start.place.frameStart + 32#64 by bv_omega]
      rw [readOtherWord _ (apart 16 32 (by decide) (by decide) (by decide)),
        readOtherWord _ (apart 16 24 (by decide) (by decide) (by decide))]
      exact prepared.length
  have eventOrder := readerExactRun entry prepared ran
  have failed : decide (b.cpu.regs.rax ≠ 0#64) = (SnappyReference.readLength bytes).isNone := by
    cases parsed : SnappyReference.readLength bytes with
    | none => rw [parsed] at spec; simp [spec.1]
    | some data => obtain ⟨_, _⟩ := data; rw [parsed] at spec; simp [spec.1]
  have exactTrace : readerSetupEvents start.place ++
      (events ++ readerReturnEvents start.place (decide (b.cpu.regs.rax ≠ 0#64))) =
      compressedReaderEvents start.place used bytes := by
    rw [eventOrder, failed]
    rfl
  have owned (past : List (List Access)) : OwnsRows start.place past
      (readerSetupEvents start.place ++
        (events ++ readerReturnEvents start.place (decide (b.cpu.regs.rax ≠ 0#64)))) := by
    rw [exactTrace]
    exact compressedReaderOwned entry prepared (eventOrder ▸ footprint.1) past
  refine ⟨final, _, p0.append (p1.append p2), ?_, ⟨returned.live,
    returned.memory.symm ▸ initialCells, finalStack, kept, source, size, ?_, ?_⟩, exactTrace, owned⟩
  · have eventLength := ran.2.2.1
    simp only [List.length_append, readerSetupEvents, readerReturnEvents, List.length_cons, List.length_nil]
    split <;> simp only [List.length_cons, List.length_nil] <;> omega
  · intro address outside
    have localFit : (⟨start.place.frameStart, 40⟩ : Region).contains (start.place.frameStart + 24#64) 16 := by
      have mapped := entry.frameMapped
      change start.place.frameStart.toNat ≤ (start.place.frameStart + 24#64).toNat ∧
        (start.place.frameStart + 24#64).toNat + 16 ≤ start.place.frameStart.toNat + 40
      rw [BitVec.toNat_add]
      change start.place.frameStart.toNat ≤ (start.place.frameStart.toNat + 24) % 2 ^ 64 ∧
        (start.place.frameStart.toNat + 24) % 2 ^ 64 + 16 ≤ start.place.frameStart.toNat + 40
      rw [Nat.mod_eq_of_lt (by omega : start.place.frameStart.toNat + 24 < 2 ^ 64)]
      omega
    rw [returned.memory]
    exact (footprint.2 address (fun within => outside
      (Snappy.GetUncompressedLength.X86_64.containsTrans localFit within))).trans
      (beforeOutside address outside)
  · cases parse : SnappyReference.readLength bytes with
    | none =>
      rw [parse] at spec
      simpa [spec.1] using returned.pc
    | some result =>
      obtain ⟨n, taken⟩ := result
      rw [parse] at spec
      have mem := spec.2
      change b.cpu.mem = (a.mem.writeSize .q (start.place.frameStart + 24#64) (BitVec.ofNat 64 n)).writeSize .q
        (start.place.frameStart + 24#64 + 8#64) (BitVec.ofNat 64 taken) at mem
      rw [show start.place.frameStart + 24#64 + 8#64 = start.place.frameStart + 32#64 by bv_omega] at mem
      obtain ⟨nWord, takenWord⟩ := returned.values spec.1
      refine ⟨by simpa [spec.1] using returned.pc, ?_, ?_⟩
      · rw [nWord, mem, readOtherWord _ (apart 24 32 (by decide) (by decide) (by decide)),
          readSize_writeSize_q]
      · rw [takenWord, mem, readSize_writeSize_q]

theorem replayCompressedReader {start : Invocation} (entry : Entry start) {s : Cpu}
    {used : Nat} {bytes : List UInt8} (setup : ReaderSetup start s used bytes) :
    ∃ final trace, Path start.place.code trace s final ∧ trace.length ≤ 98 ∧
      CompressedHeader start s final used bytes := by
  obtain ⟨final, trace, ran, count, header, _, _⟩ := replayCompressedReaderDetailed entry setup
  exact ⟨final, trace, ran, count, header⟩

end Snappy.FrameUncompress.X86_64

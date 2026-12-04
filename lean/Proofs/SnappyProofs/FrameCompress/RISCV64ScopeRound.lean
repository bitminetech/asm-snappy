import SnappyProofs.FrameCompress.RISCV64ScopePacket

noncomputable section

set_option maxRecDepth 35000
set_option maxHeartbeats 12000000

namespace Snappy.FrameCompress.RISCV64
open LeanRV64D SnappyProofs.RISCV64Scalar
open Snappy.Compress.RISCV64
open Snappy.ReadLength.RISCV64 (Event site)
local notation "WriteCovers" => Snappy.UncompressBlock.RISCV64.Covers

theorem scopeChoice {s : Invocation} (entry : Entry rawImage s) (past : List Event)
    (cursor : WritesSpan past (s.place.stackAt 104) 8) (crc : WritesSpan past (s.place.stackAt 96) 8) :
    Scoped s past (payloadChoiceTrace s.place) := by
  have stack (i : Nat) (fits : i + 8 ≤ 112) : Readable s.place (s.place.stackAt i) 8 :=
    .inr (.inl (stackWithin entry fits (by decide)))
  have pointer := scopedRead entry past 208 2 8 (s.place.stackAt 104) (by decide)
    (stack 104 (by decide)) (fun i bound => .inr (cursor i bound))
  exact pointer.append ((scopedPure entry _ 210 4 (by decide)).append
    ((scopedPure entry _ 214 4 (by decide)).append ((scopedPure entry _ 218 4 (by decide)).append
      ((scopedRead entry _ 222 2 8 (s.place.stackAt 96) (by decide) (stack 96 (by decide))
        (fun i lane => .inr ((((crc i lane).extend (later := [_])).extend (later := [_])).extend (later := [_])).extend)).append
        (scopedPure entry _ 224 4 (by decide))))))

theorem scopeRound {s : Invocation} (entry : Entry rawImage s) (space : ProducesOutput s.place)
    (past : List Event) {before after : Cursor s} {position cursor width : Nat}
    {data packet : List UInt8} {trace : List Event}
    (round : PacketRound s before after position cursor width data packet trace) : Scoped s past trace := by
  obtain ⟨atChoice, atEmit, encoded, crc, raw, phase, chosen, schedule, _⟩ := round.schedule
  obtain ⟨atCRC, crcReady, crcEvents⟩ := phase.crc
  obtain ⟨atRaw, rawReady, returned⟩ := phase.invoked
  let introTrace := encodePrefixTrace s.place position
  let init := linearTrace s.place.code 160 varintSetup
  let varint := scheduleVarint s.place 3 width (preambleAt s.place)
  let args := rawArgsTrace s.place
  let mid := past ++ introTrace ++ crc ++ init ++ varint ++ args
  have first := scopeStartRound entry past position
  have descriptors := descriptorWritten s.place position
  have checksum : Scoped s (past ++ introTrace) crc := by
    rw [crcEvents]
    exact scopeCRC entry _ crcReady descriptors.1.prepend descriptors.2.prepend
  have varintStart : Scoped s (past ++ introTrace ++ crc) init :=
    (scopedPure entry _ 160 2 (by decide)).append (scopedPure entry _ 162 2 (by decide))
  have varintBody : Scoped s (past ++ introTrace ++ crc ++ init) varint :=
    scopeVarint entry _ 3 width _ (fun _ bound => scratch_preamble_bytes entry space bound)
  have rawArgs : Scoped s (past ++ introTrace ++ crc ++ init ++ varint) args := scopeRawArgs entry _
  have descriptorSpan : WritesSpan mid (s.place.stackAt 80) 16 := by
    have next : s.place.stackAt 80 + BitVec.ofNat 64 8 = s.place.stackAt 88 := stackAt_add _ _ _
    intro i lane
    by_cases split : i < 8
    · exact ((((descriptors.1 i split).prepend (earlier := past)).extend (later := crc)).extend (later := init)
        |>.extend (later := varint)).extend
    · have second := descriptors.2 (i - 8) (by omega)
      rw [← next, BitVec.add_assoc, BitVec.ofNat_add_ofNat, show 8 + (i - 8) = i by omega] at second
      exact ((((second.prepend (earlier := past)).extend (later := crc)).extend (later := init)).extend
        (later := varint)).extend
  have cursorSpan : WritesSpan mid (s.place.stackAt 104) 8 := (rawCursorWritten s.place).prepend
  have rawBody : Scoped s mid raw := scopeRaw entry mid rawReady returned descriptorSpan cursorSpan
  let chosenTrace := payloadChoiceTrace s.place
  have choice : Scoped s (mid ++ raw) chosenTrace := by
    apply scopeChoice entry _ cursorSpan.extend
    have written : WritesSpan crc (s.place.stackAt 96) 8 := crcEvents.symm ▸ crcWrites crcReady
    exact ((((written.prepend (before := past ++ introTrace)).extend (after := init)).extend
      (after := varint)).extend (after := args)).extend
  have oldPreamble : WritesSpan varint (preambleAt s.place) (Snappy.FrameCompress.preamble width).length :=
    preambleWritten s.place 3 width _
  have rawSpan : WritesSpan raw (rawTarget s.place width) encoded.size := rawCoverage (raw_entry entry rawReady) returned.result
  have assembled : WritesSpan ((varint ++ args) ++ raw) (preambleAt s.place) (encodedPayload width encoded).length := by
    rw [encodedPayload_length]
    exact (oldPreamble.extend (after := args)).join rawSpan
  have copied
      (i : Nat) (inside : i < (packetPayload s.place position width encoded).length) :
      Borrowed s.place
        (packetSource s.place position (packetKind width encoded) + BitVec.ofNat 64 i) 1 ∨
      WriteCovers (mid ++ raw ++ chosenTrace)
        (packetSource s.place position (packetKind width encoded) + BitVec.ofNat 64 i) := by
    by_cases fallback : chooseUncompressed (encodedPayload width encoded).length width
    · simp only [packetKind, packetPayload, packetSource, ite_eq_left fallback] at inside ⊢
      rw [rawPayload_length phase.fits] at inside
      exact .inl (.inr (.inl (loadPayload entry phase.fits inside)))
    · simp only [packetKind, packetPayload, packetSource, ite_eq_right fallback] at inside ⊢
      have earlier := assembled i inside
      exact .inr (by
        simpa only [mid, List.append_assoc] using
          (earlier.prepend (earlier := past ++ introTrace ++ crc ++ init)).extend (later := chosenTrace))
  have packetScope := scopePacket entry (mid ++ raw ++ chosenTrace) chosen copied
  have front := first.append checksum
  have phase1 : Scoped s past ((introTrace ++ crc) ++ init) :=
    front.append (by simpa only [List.append_assoc] using varintStart)
  have phase2 : Scoped s past (((introTrace ++ crc) ++ init) ++ varint) :=
    phase1.append (by simpa only [List.append_assoc] using varintBody)
  have phase3 : Scoped s past ((((introTrace ++ crc) ++ init) ++ varint) ++ args) :=
    phase2.append (by simpa only [List.append_assoc] using rawArgs)
  have phase4 : Scoped s past (((((introTrace ++ crc) ++ init) ++ varint) ++ args) ++ raw) :=
    phase3.append (by simpa only [mid, List.append_assoc] using rawBody)
  have phase5 : Scoped s past ((((((introTrace ++ crc) ++ init) ++ varint) ++ args) ++ raw) ++ chosenTrace) :=
    phase4.append (by simpa only [mid, List.append_assoc] using choice)
  rw [schedule, roundTrace]
  apply phase5.append
  simpa only [mid, List.append_assoc] using packetScope

theorem scopeLoop {s : Invocation} (entry : Entry rawImage s) (space : ProducesOutput s.place)
    (past : List Event) {position cursor : Nat} {trace : List Event} {encoded : List UInt8}
    (schedule : LoopSchedule s position cursor trace encoded) : Scoped s past trace := by
  induction schedule generalizing past with
  | done => exact scopedPure entry past 128 4 (by decide)
  | step packet _ ih => exact (scopeRound entry space past packet).append (ih _)

end Snappy.FrameCompress.RISCV64

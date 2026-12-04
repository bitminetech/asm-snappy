import SnappyProofs.FrameCompress.X86_64ChunkGrants

namespace Snappy.FrameCompress.X86_64

open X86
open Snappy.ReadLength.X86_64 (Access)
open Snappy.CompressBlock.X86_64 (ContainsByte Extent)

set_option maxHeartbeats 12000000

theorem RoundSchedule.grants {s : Invocation} {position cursor width : Nat} {block : List UInt8}
    {events : List Observation} {known : Val → Prop} (entry : Entry s)
    (round : RoundSchedule s position cursor width block events) :
    Grants s known (events.map Observation.accesses) := by
  obtain ⟨start, finish, result, raw, layout, actual, encoded, _, shape, observed⟩ := round.encoded
  let source := (chunkBytes s position width).toList
  let kind := chooseKind source.length block.length
  let payload := choosePayload kind source block
  let guards := chunkCheckTrace s.place.code ++ chunkLimitTrace s.place.code
  let crcArgs := checksumCallTrace s.place.code s.place.localBase
  let crcRows := (crcSchedule s.place position (chunkBytes s position width)).map checksumAccesses
  let preEntry := preambleEntryTrace s.place.code s.place.localBase
  let preRows := varintTrace s.place.code (preambleAt s.place) width 3
  let rawArgs := encoderCallTrace s.place.code s.place.localBase
  let rawRows := (rawGroups raw []).map Observation.accesses
  let crcBegin := guards ++ crcArgs
  let crcDone := crcBegin ++ crcRows
  let preBegin := crcDone ++ preEntry
  let preDone := preBegin ++ preRows
  let rawBegin := preDone ++ rawArgs
  let rounds := rawBegin ++ rawRows
  have scratch := layout.scratchBound
  have writable {n : Nat} (fits : blockOffset + n ≤ s.place.scratchCapacity) {a : Val}
      (hit : ContainsByte (preambleAt s.place) n a) : writes s a := by
    exact .inr (.inl (slice_contains (parent := ⟨s.place.scratch, s.place.scratchCapacity⟩) fits hit))
  have crcStart : Grants s known crcBegin := by
    exact ((grant_chunk_check s).append (grant_chunk_limit s)).append (grant_crc_args s)
  have afterCrc : Grants s known crcDone := crcStart.append (grant_crc round.checksum (fun a seed => by
    apply Or.inr
    apply WrittenRows.append.mpr
    apply Or.inr
    exact seed.elim (written_crc_descriptor s) (written_crc_return s)))
  have haveSize {a : Val} (hit : (stackWord s 8).contains a) : WrittenRows crcDone a := by
    exact WrittenRows.append.mpr (.inl (WrittenRows.append.mpr (.inr (written_stack_eight s hit))))
  have afterPre : Grants s known preDone := by
    apply Grants.append (afterCrc.append (grant_preamble_entry s (fun a hit => .inr (haveSize hit))))
    exact grant_varint 3 (fun a hit => writable (by unfold blockOffset; omega) hit)
  have beforeRaw : Grants s known rawBegin := afterPre.append (grant_raw_args s)
  have rawReady : ∀ a, EncoderSeed s a → known a ∨ WrittenRows rawBegin a := by
    intro a seed
    apply Or.inr
    rcases seed with desc | cur | link
    · have first : WrittenRows crcArgs a := written_crc_descriptor s desc
      simp only [rawBegin, preDone, preBegin, crcDone, crcBegin, WrittenRows.append]
      exact .inl (.inl (.inl (.inl (.inr first))))
    · exact WrittenRows.append.mpr (.inr (written_raw_cursor s (stackWord_at.symm ▸ cur)))
    · exact WrittenRows.append.mpr (.inr (written_raw_return s link))
  have rawPath : LinkedPath s.place.code start finish (rawGroups raw []) := (encoder_grouped actual.2).1
  have allPrefix : Grants s known rounds := beforeRaw.append (encoded.grants layout rawReady rawPath)
  have sizeReady {a : Val} (hit : (stackWord s 8).contains a) :
      known a ∨ WrittenRows rounds a := by
    simp only [rounds, rawBegin, preDone, preBegin, WrittenRows.append]
    exact .inr (.inl (.inl (.inl (.inl (haveSize hit)))))
  have crcReady {a : Val} (hit : (stackWord s 16).contains a) :
      known a ∨ WrittenRows rounds a := by
    simp only [rounds, rawBegin, preDone, preBegin, crcDone, WrittenRows.append]
    exact .inr (.inl (.inl (.inl (.inl (.inr (written_crc_result s position width hit))))))
  have cursorReady {a : Val} (hit : (stackWord s 24).contains a) :
      known a ∨ WrittenRows rounds a := by
    exact .inr (WrittenRows.append.mpr (.inl (WrittenRows.append.mpr (.inr (written_raw_cursor s hit)))))
  have copyInput (a : Val) (hit : ContainsByte (chosenAddress s.place position kind) payload.length a) :
      borrowedReads s a ∨ writes s a ∧ (known a ∨ WrittenRows rounds a) := by
    have selected : kind = .compressed ∨ kind = .uncompressed := by cases kind <;> simp
    rcases selected with comp | plain
    · have hitBlock : ContainsByte (preambleAt s.place) block.length a := by
        simpa only [payload, comp, choosePayload, chosenAddress] using hit
      let groupCount := (Snappy.FrameCompress.preamble width).length
      have total : block.length = groupCount + result.size := by
        rw [shape, List.length_append, input_list_size]
      have resultFit := encoded.encoding.1
      rw [chunk_size layout.inputBound] at resultFit
      have prefixFit := Snappy.FrameCompress.preamble_size width layout.chunkBound
      have buy : blockOffset + block.length ≤ s.place.scratchCapacity := by
        rw [total]
        unfold SnappyReference.blockBound at resultFit
        unfold blockOffset
        change groupCount ≤ 3 at prefixFit
        have widthSafe := layout.chunkBound
        omega
      refine .inr ⟨writable buy hitBlock, .inr ?_⟩
      obtain ⟨i, hi, addr⟩ := hitBlock
      change i < block.length at hi
      by_cases pre : i < groupCount
      · have saved : WrittenRows preRows a := varint_written 3 ⟨i, pre, addr⟩
        exact WrittenRows.append.mpr (.inl (WrittenRows.append.mpr (.inl (WrittenRows.append.mpr (.inr saved)))))
      · have indexed : 32776 + groupCount + (i - groupCount) = 32776 + i := by omega
        have lane : ContainsByte (s.place.scratch + BitVec.ofNat 64 (32776 + groupCount)) result.size a := by
          exact ⟨i - groupCount, by omega, by
            change a = s.place.scratch + BitVec.ofNat 64 (32776 + groupCount) + BitVec.ofNat 64 (i - groupCount)
            rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat, indexed]
            simpa [preambleAt, blockOffset, BitVec.add_assoc, BitVec.ofNat_add_ofNat] using addr⟩
        exact WrittenRows.append.mpr (.inr (encoded.output_written layout entry lane))
    · have len : source.length = width := by rw [input_list_size, chunk_size layout.inputBound]
      have src : (slice s.place.payload position width).contains a := by
        change ContainsByte (s.place.source + BitVec.ofNat 64 position) width a
        simpa only [payload, plain, choosePayload, chosenAddress, len] using hit
      exact .inl (.inr (.inl (slice_contains layout.inputBound src)))
  have outputFit : cursor + 8 + payload.length ≤ s.place.outputCapacity := round.packetFits
  have copyOutput (a : Val) (hit : ContainsByte
      (s.place.target + BitVec.ofNat 64 cursor + 8#64) payload.length a) : writes s a := by
    have address : s.place.target + BitVec.ofNat 64 cursor + 8#64 =
        (slice ⟨s.place.target, s.place.outputCapacity⟩ (cursor + 8) payload.length).base := by
      rw [slice, BitVec.ofNat_add, BitVec.add_assoc]
    rw [address] at hit
    exact .inr (.inr (slice_contains outputFit hit))
  have suffix : Grants s (fun a => known a ∨ WrittenRows rounds a)
      (roundSuffixTrace s position cursor kind payload.length) := by
    unfold roundSuffixTrace
    simp only [List.append_assoc]
    apply Grants.append (grant_select s (fun _ => sizeReady) (fun _ => crcReady) (fun _ => cursorReady))
    apply Grants.append (grant_chosen_header s (cursor := cursor) kind (fun _ hit => .inl (sizeReady hit)) (by omega))
    apply Grants.append ((grant_copy kind payload.length copyInput copyOutput).mono (fun _ h => .inl (.inl h)))
    apply Grants.append (grant_chosen_join s kind)
    exact grant_advance s (fun _ hit => .inl (.inl (.inl (.inl (sizeReady hit)))))
  have combined := allPrefix.append suffix
  rw [observed]
  simpa only [rounds, rawBegin, preDone, preBegin, crcDone, crcBegin, guards, crcArgs, crcRows, preEntry, preRows,
    rawArgs, rawRows, roundPrefixTrace, source, kind, payload, List.append_assoc] using combined

end Snappy.FrameCompress.X86_64

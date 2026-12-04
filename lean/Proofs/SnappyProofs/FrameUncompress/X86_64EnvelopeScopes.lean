import SnappyProofs.FrameUncompress.X86_64PhaseScopes
import SnappyProofs.FrameUncompress.X86_64Envelope
import SnappyProofs.FrameUncompress.X86_64DataPrelude
import SnappyProofs.FrameUncompress.X86_64AdvanceChunk

namespace Snappy.FrameUncompress.X86_64

set_option maxHeartbeats 3000000

open X86
open Snappy.ReadLength.X86_64 (Access)

section
local macro "scope_envelope_row" : tactic =>
  `(tactic| (apply OwnsRows.step <;>
    try (intro access present; simp [fetchEvent] at present;
         (first | subst access | (rcases present with equal | equal <;> subst access)))))

set_option maxRecDepth 25000 in
theorem headerScope {start : Invocation} (entry : Entry start) (past : List (List Access))
    {used : Nat} (fits : used + 4 ≤ start.place.bytes.size) :
    OwnsRows start.place past (headerEvents start used) := by
  have borrowed {h} : Owned start.place h ⟨.read, start.place.data + BitVec.ofNat 64 used, 4⟩ :=
    ownsBorrowedRead entry (by simp [Placement.borrowed]) (inputPartContains entry fits)
  unfold headerEvents
  repeat' scope_envelope_row
  all_goals first
    | exact OwnsRows.empty
    | exact borrowed
    | apply ownsLocalStoreAt entry <;> decide
    | apply ownsWrapperFetchAt entry <;> decide

theorem envelopeWidthWritten (start : Invocation) (used width : Nat) (tag : UInt8) :
    LocalWordWritten start.place 56 (envelopeEvents start used width tag) := by
  unfold envelopeEvents
  have head : LocalWordWritten start.place 56 (headerEvents start used) :=
    storedLocal 99 5 (by simp [headerEvents, fetchEvent])
  exact (head.extend _).extend _

set_option maxRecDepth 25000 in
theorem envelopeScope {start : Invocation} (entry : Entry start) (past : List (List Access))
    {used width : Nat} {tag : UInt8} (fits : used + 4 ≤ start.place.bytes.size) :
    OwnsRows start.place past (envelopeEvents start used width tag) := by
  unfold envelopeEvents
  have firstTag {history} : OwnsRows start.place history (firstTagTrace start.place used) := by
    unfold firstTagTrace
    split <;> simp only [List.cons_append, List.nil_append]
    all_goals repeat' scope_envelope_row
    all_goals first | exact OwnsRows.empty | apply ownsWrapperFetchAt entry <;> decide
  apply OwnsRows.append ((headerScope entry _ fits).append firstTag)
  by_cases missing : missingIdentifier used tag
  · simpa only [missing, ite_true] using (OwnsRows.empty : OwnsRows start.place _ [])
  simp only [missing, ite_false]
  have reserved {history} : OwnsRows start.place history (reservedEvents start.place) := by
    unfold reservedEvents
    repeat' scope_envelope_row
    all_goals first | exact OwnsRows.empty | apply ownsWrapperFetchAt entry <;> decide
  apply OwnsRows.append reserved
  by_cases bad : reservedTag tag
  · simp only [bad, ite_true]; exact OwnsRows.empty
  simp only [bad, ite_false]
  have bounds {history} : OwnsRows start.place history (boundsEvents start.place used width) := by
    unfold boundsEvents
    split <;> simp only [List.cons_append, List.nil_append]
    all_goals repeat' scope_envelope_row
    all_goals first | exact OwnsRows.empty | apply ownsWrapperFetchAt entry <;> decide
  apply OwnsRows.append bounds
  by_cases short : start.place.bytes.size < used + 4 + width
  · simp only [short, ite_true]; exact OwnsRows.empty
  simp only [short, ite_false]
  unfold dispatchEvents
  split <;> simp only [List.cons_append, List.nil_append]
  all_goals repeat' scope_envelope_row
  all_goals first | exact OwnsRows.empty | apply ownsWrapperFetchAt entry <;> decide

set_option maxRecDepth 25000 in
theorem dataPreludeScope {start : Invocation} (entry : Entry start) (past : List (List Access))
    {source : Val} (fits : start.place.framedBytes.contains source 4) :
    OwnsRows start.place past (dataPreludeEvents start.place source) := by
  have borrowed {h} : Owned start.place h ⟨.read, source, 4⟩ :=
    ownsBorrowedRead entry (by simp [Placement.borrowed]) fits
  unfold dataPreludeEvents
  repeat' scope_envelope_row
  all_goals first
    | exact OwnsRows.empty
    | exact borrowed
    | apply ownsLocalStoreAt entry <;> decide
    | apply ownsWrapperFetchAt entry <;> decide

theorem expectedChecksumWritten (p : Placement) (source : Val) :
    LocalWordWritten p 40 (dataPreludeEvents p source) :=
  storedLocal 190 5 (by simp [dataPreludeEvents, fetchEvent])

set_option maxRecDepth 25000 in
theorem advanceChunkScope {start : Invocation} (entry : Entry start) (past : List (List Access))
    (width : LocalWordWritten start.place 56 past) :
    OwnsRows start.place past (advanceChunkEvents start.place) := by
  unfold advanceChunkEvents
  repeat' scope_envelope_row
  all_goals first
    | exact OwnsRows.empty
    | apply ownsWrapperFetchAt entry <;> decide
    | exact readStoredLocal entry (offset := 56) (width := 8) (by decide) (by decide) width

end

end Snappy.FrameUncompress.X86_64

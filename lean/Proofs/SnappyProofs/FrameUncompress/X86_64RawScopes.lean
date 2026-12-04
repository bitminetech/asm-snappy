import SnappyProofs.FrameUncompress.X86_64PhaseScopes
import SnappyProofs.FrameUncompress.X86_64RawWrites

namespace Snappy.FrameUncompress.X86_64

set_option maxHeartbeats 3000000

open X86
open Snappy.ReadLength.X86_64 (Access)

set_option maxRecDepth 25000 in
theorem rawSetupScope {start : Invocation} (entry : Entry start) (past : List (List Access)) :
    OwnsRows start.place past (rawSetupEvents start.place) := by
  unfold rawSetupEvents localStoreEvent
  apply OwnsRows.step
  · intro a h
    simp [fetchEvent] at h
    subst a
    apply ownsWrapperFetchAt entry <;> decide
  apply OwnsRows.step
  · intro a h
    simp only [fetchEvent, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · apply ownsWrapperFetchAt entry <;> decide
    · apply ownsLocalStoreAt entry <;> decide
  apply OwnsRows.step
  · intro a h
    simp only [fetchEvent, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · apply ownsWrapperFetchAt entry <;> decide
    · apply ownsLocalStoreAt entry <;> decide
  exact OwnsRows.empty

theorem rawBodyScope {start : Invocation} (entry : Entry start) (past : List (List Access))
    {offset width produced : Nat} (source : offset + width ≤ start.place.bytes.size)
    (dest : 24 + produced + width ≤ start.place.capacity) :
    OwnsRows start.place past (rawBodyEvents start.place offset width produced) := by
  unfold rawBodyEvents
  apply OwnsRows.append (rawSetupScope entry _)
  apply OwnsRows.append (rawCopyOwned entry width _ (inputPartContains entry source) (outputPartContains entry dest))
  apply OwnsRows.step
  · intro a h
    simp [fetchEvent] at h
    subst a
    apply ownsWrapperFetchAt entry <;> decide
  exact OwnsRows.empty

theorem rawBodyDescriptorWritten (p : Placement) (offset width produced : Nat) :
    LocalWordWritten p 24 (rawBodyEvents p offset width produced) ∧
    LocalWordWritten p 32 (rawBodyEvents p offset width produced) := by
  unfold rawBodyEvents
  constructor
  · apply LocalWordWritten.extend (storedLocal 240 5 ?_) _
    simp [rawSetupEvents, localStoreEvent]
  · apply LocalWordWritten.extend (storedLocal 245 5 ?_) _
    simp [rawSetupEvents, localStoreEvent]

end Snappy.FrameUncompress.X86_64

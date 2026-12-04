import SnappyProofs.FrameUncompress.ARM64WrapperTrace
import SnappyProofs.FrameUncompress.ARM64LiveMemory

namespace Snappy.FrameUncompress.ARM64

open Arm64
open Snappy.ReadLength.ARM64 (Region containsOffset)
open Snappy.UncompressBlock.ARM64 (Access StoresAt)

set_option maxRecDepth 22000
set_option maxHeartbeats 5700000

inductive Owned (s : Invocation) : List Access → List Access → Prop
  | stop (earlier : List Access) : Owned s earlier []
  | step {earlier later : List Access} {event : Access} (grant : OwnsEvent s earlier event)
      (tail : Owned s (earlier ++ [event]) later) : Owned s earlier (event :: later)

theorem ownedWithPrevious {s : Invocation} {earlier first : List Access} {event : Access}
    (allowed : OwnsEvent s earlier event) :
    OwnsEvent s (first ++ earlier) event := by
  intro a live
  have h := allowed a live
  cases kind : event.kind <;> rw [kind] at h
  case read =>
    rcases h with borrowed | stack | capacity | ⟨out, past, occurs, write, touches⟩
    · exact .inl borrowed
    · exact .inr (.inl stack)
    · exact .inr (.inr (.inl capacity))
    · exact .inr (.inr (.inr ⟨out, past, List.mem_append_right _ occurs, write, touches⟩))
  all_goals exact h

theorem Owned.prepend {s : Invocation} {earlier later : List Access}
    (trace : Owned s earlier later) (before : List Access) : Owned s (before ++ earlier) later := by
  induction trace with
  | stop _ => exact .stop _
  | step owns rest ih => exact .step (ownedWithPrevious owns) (by simpa only [List.append_assoc] using ih)

theorem Owned.join {s : Invocation} {earlier first last : List Access}
    (trace : Owned s earlier first) (tail : Owned s (earlier ++ first) last) :
    Owned s earlier (first ++ last) := by
  induction trace with
  | stop _ => simpa only [List.append_nil, List.nil_append] using tail
  | step grant rest ih =>
    refine .step grant ?_
    apply ih
    simpa only [List.append_assoc, List.singleton_append] using tail

theorem Owned.split {s : Invocation} {earlier first last : List Access}
    (combined : Owned s earlier (first ++ last)) : Owned s earlier first ∧ Owned s (earlier ++ first) last := by
  induction first generalizing earlier with
  | nil => exact ⟨.stop _, by simpa only [List.append_nil, List.nil_append] using combined⟩
  | cons event rest ih =>
    cases combined with
    | step allowed tail =>
      obtain ⟨initial, following⟩ := ih tail
      exact ⟨.step allowed initial, by simpa only [List.append_assoc, List.singleton_append] using following⟩

theorem Owned.prefixAt {s : Invocation} {earlier trace : List Access}
    (owns : Owned s earlier trace) {pre later : List Access} {event : Access}
    (shape : trace = pre ++ event :: later) : OwnsEvent s (earlier ++ pre) event := by
  induction owns generalizing pre with
  | stop _ =>
    cases pre <;> simp at shape
  | step grant rest ih =>
    cases pre with
    | nil =>
      simp only [List.nil_append, List.cons.injEq] at shape
      rcases shape with ⟨rfl, _⟩
      simpa only [List.append_nil] using grant
    | cons next prefixTail =>
      simp only [List.cons_append, List.cons.injEq] at shape
      have allowed := ih shape.2
      simpa only [List.append_assoc, List.singleton_append, shape.1] using allowed

theorem ownedFootprint {s finish : Invocation} {trace : List Access}
    (owns : Owned s [] trace) (memory : MemoryFrame s finish.cpu.mem) : Footprint s finish trace := by
  refine ⟨?_, memory.cells⟩
  intro earlier event later shape
  have permitted := owns.prefixAt shape
  have allowed : OwnsEvent s earlier event := by simpa only [List.nil_append] using permitted
  exact ⟨allowed, fun other share => ownedPreventsConflict allowed share⟩

theorem touchesContained {access : Access} {region : Region} (valid : region.valid)
    (inside : region.contains ⟨access.base, access.bytes⟩) {a : Addr}
    (touches : Touched access a) : region.contains ⟨a, 1⟩ := by
  obtain ⟨i, within, rfl⟩ := touches
  exact regionLane valid inside within

theorem storesAtEarlier {earlier : List Access} {a : Addr} :
    StoresAt earlier a ↔ ∃ w ∈ earlier, w.kind = .write ∧ Touched w a := Iff.rfl

end Snappy.FrameUncompress.ARM64

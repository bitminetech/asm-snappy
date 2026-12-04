import SnappyProofs.FrameCompress.X86_64Callable
import SnappyProofs.CompressBlock.X86_64Ownership

namespace Snappy.FrameCompress.X86_64
open X86
open Snappy.ReadLength.X86_64 (Access AccessKind)
open Snappy.CompressBlock.X86_64 (ContainsByte ReadHistory KnownAfter WrittenBytes)

def asRaw (event : Access) : Snappy.CompressBlock.X86_64.Access :=
  match event.kind with
  | .fetch => .fetch event.address event.width
  | .read => .read event.address event.width
  | .write => .write event.address event.width

def flatten (trace : List Observation) : List Snappy.CompressBlock.X86_64.Access :=
  (trace.flatMap Observation.accesses).map asRaw

theorem encoder_history {initial : Val → Prop} {trace : List Snappy.CompressBlock.X86_64.Access}
    (actual : ReadHistory initial trace) : ReadHistory initial ((encoderAccesses trace).map asRaw) := by
  induction actual with
  | nil => exact .nil _
  | @next known event rest allowed history ih =>
    cases event with
    | fetch a n => exact .next allowed ih
    | read a n => exact .next allowed ih
    | write a n => exact .next allowed ih
    | retire a =>
      have granted : KnownAfter known [.retire a] = known := by
        funext loc
        simp [KnownAfter, WrittenBytes]
      rw [granted] at ih
      exact ih

theorem EncodedBlock.history {s : Invocation} {ready finish : Cpu} {position count groups : Nat}
    {result : ByteArray} {events : List Observation}
    (encoded : EncodedBlock s ready finish position count groups result events) :
    ReadHistory (Snappy.CompressBlock.X86_64.InitialKnown ready) (flatten events) := by
  obtain ⟨source, _, _, access, _, _, _, converted⟩ := encoded.measured
  unfold flatten
  rw [converted]
  exact encoder_history access

theorem flatten_append (a b : List Observation) : flatten (a ++ b) = flatten a ++ flatten b := by
  simp [flatten, List.flatMap_append]

theorem written_any {trace : List Observation} {a : Val} (hit : WrittenBytes (flatten trace) a) :
    ∃ row ∈ trace, ∃ event ∈ row.accesses, event.kind = .write ∧ byteOf event a := by
  obtain ⟨start, width, seen, included⟩ := hit
  obtain ⟨event, lifted, encoded⟩ := List.mem_map.mp seen
  obtain ⟨row, observed, member⟩ := List.mem_flatMap.mp lifted
  refine ⟨row, observed, event, member, ?_, ?_⟩
  · cases event with
    | mk kind addr len => cases kind <;> simp [asRaw] at encoded ⊢
  · cases event with
    | mk kind addr len =>
      cases kind <;> simp [asRaw] at encoded
      rcases encoded with ⟨rfl, rfl⟩
      exact included

private theorem history_first_read {known : Val → Prop} {rest : List Snappy.CompressBlock.X86_64.Access}
    {start : Val} {width : Nat} (history : ReadHistory known (.read start width :: rest)) :
    ∀ i < width, known (start + BitVec.ofNat 64 i) := by
  cases history with
  | next allowed _ => exact allowed

private theorem history_suffix {known : Val → Prop} {a b : List Snappy.CompressBlock.X86_64.Access}
    (history : ReadHistory known (a ++ b)) : ReadHistory (KnownAfter known a) b := by
  induction a generalizing known with
  | nil =>
    change ReadHistory known b at history
    have same : KnownAfter known [] = known := by funext a; simp [KnownAfter, WrittenBytes]
    rw [same]
    exact history
  | cons first rest ih =>
    cases history with
    | next _ later =>
      rw [show first :: rest = [first] ++ rest by rfl, ← KnownAfter.append]
      exact ih later

/-- A flattened history implies the row-level access chronology when a
single retirement never both reads and writes data. -/
theorem history_row_read {trace previous suffix : List Observation} {row : Observation} {initial : Val → Prop}
    (history : ReadHistory initial (flatten trace))
    (form : trace = previous ++ row :: suffix)
    (unmixed : ∀ a ∈ row.accesses, a.kind ≠ .write) {read : Access}
    (observed : read ∈ row.accesses) (kind : read.kind = .read) {address : Val}
    (lane : byteOf read address) :
    initial address ∨
      ∃ prior ∈ previous, ∃ event ∈ prior.accesses, event.kind = .write ∧ byteOf event address := by
  obtain ⟨head, tail, atRead⟩ := List.append_of_mem observed
  rw [form, flatten_append] at history
  have afterPrevious := history_suffix history
  have events : flatten (row :: suffix) = head.map asRaw ++ asRaw read :: (tail.map asRaw ++ flatten suffix) := by
    simp [flatten, atRead, List.flatMap_cons, List.append_assoc]
  rw [events] at afterPrevious
  have direct := history_suffix afterPrevious
  have e : asRaw read = .read read.address read.width := by simp [asRaw, kind]
  rw [e] at direct
  obtain ⟨i, hi, rfl⟩ := lane
  have allowed := history_first_read direct i hi
  rcases allowed with (pre | written) | newest
  · exact .inl pre
  · exact .inr (written_any written)
  · obtain ⟨start, width, seen, _⟩ := newest
    obtain ⟨elt, member, rep⟩ := List.mem_map.mp seen
    have kindElt : elt.kind = .write := by cases elt with | mk tag _ _ => cases tag <;> simp [asRaw] at rep ⊢
    exact (unmixed elt (atRead.symm ▸ List.mem_append_left _ member) kindElt).elim

end Snappy.FrameCompress.X86_64

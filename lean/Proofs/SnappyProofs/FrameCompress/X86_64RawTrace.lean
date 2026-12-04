import SnappyProofs.FrameCompress.X86_64TraceAlignment
import SnappyProofs.FrameCompress.X86_64EncoderRelative

namespace Snappy.FrameCompress.X86_64
open X86
open Snappy.CompressBlock.X86_64 (Site WrittenBytes KnownAfter)

def rawGroups : List Snappy.CompressBlock.X86_64.Access → List Snappy.ReadLength.X86_64.Access →
    List Observation
  | [], _ => []
  | .retire next :: rest, accumulated => ⟨accumulated.reverse, next⟩ :: rawGroups rest []
  | .fetch start width :: rest, accumulated => rawGroups rest (⟨.fetch, start, width⟩ :: accumulated)
  | .read start width :: rest, accumulated => rawGroups rest (⟨.read, start, width⟩ :: accumulated)
  | .write start width :: rest, accumulated => rawGroups rest (⟨.write, start, width⟩ :: accumulated)

private theorem observation_piece (site : Site) (cpu : Cpu) (address : Val) :
    Snappy.CompressBlock.X86_64.Access.retire address ∉ site.dataAccesses cpu := by
  unfold Site.dataAccesses
  have operand (op : Operand) (size : Size) (pc : Val) :
      Snappy.CompressBlock.X86_64.Access.retire address ∉
        Snappy.CompressBlock.X86_64.readOperandAccess size cpu pc op := by
    cases op <;> simp [Snappy.CompressBlock.X86_64.readOperandAccess]
  split <;> simp [operand]

private theorem fold_raw {events rest : List Snappy.CompressBlock.X86_64.Access}
    (continues : ∀ addr, .retire addr ∉ events) :
    ∀ earlier, rawGroups (events ++ rest) earlier =
      rawGroups rest ((encoderAccesses events).reverse ++ earlier) := by
  induction events with
  | nil => intro; rfl
  | cons event tail ih =>
    intro earlier
    have keep : ∀ a, .retire a ∉ tail :=
      fun a seen => continues a (List.mem_cons_of_mem _ seen)
    cases event with
    | retire a => exact (continues a (by simp)).elim
    | fetch base width =>
      simpa [rawGroups, encoderAccesses, List.filterMap, List.reverse_cons, List.append_assoc] using
        ih keep (⟨.fetch, base, width⟩ :: earlier)
    | read base width =>
      simpa [rawGroups, encoderAccesses, List.filterMap, List.reverse_cons, List.append_assoc] using
        ih keep (⟨.read, base, width⟩ :: earlier)
    | write base width =>
      simpa [rawGroups, encoderAccesses, List.filterMap, List.reverse_cons, List.append_assoc] using
        ih keep (⟨.write, base, width⟩ :: earlier)

theorem rawGroups_one (site : Site) (cpu next : Cpu) (tail : List Snappy.CompressBlock.X86_64.Access) :
    rawGroups (site.observation cpu next ++ tail) []
      = ⟨encoderAccesses (site.observation cpu next), next.rip⟩ :: rawGroups tail [] := by
  let head := Snappy.CompressBlock.X86_64.Access.fetch cpu.rip site.bytes.length :: site.dataAccesses cpu
  have event : site.observation cpu next = head ++ [.retire next.rip] := rfl
  have noReturn : ∀ a, Snappy.CompressBlock.X86_64.Access.retire a ∉ head := by
    intro a
    simp [head, observation_piece]
  rw [event, List.append_assoc, fold_raw noReturn]
  simp [rawGroups, encoderAccesses, List.filterMap_append]

theorem encoder_grouped {base : Val} {start finish : Cpu} {count : Nat}
    {events : List Snappy.CompressBlock.X86_64.Access}
    (raw : Snappy.CompressBlock.X86_64.Invocation (blockBase base) start finish count events) :
    LinkedPath base start finish (rawGroups events []) ∧ (rawGroups events []).length = count ∧
      (rawGroups events []).flatMap Observation.accesses = encoderAccesses events := by
  induction raw with
  | @returned beginAt endAt site last _ =>
    have h := rawGroups_one site beginAt endAt []
    rw [List.append_nil] at h
    rw [h]
    exact ⟨.more (.encoder last) (.done _), rfl, by simp [rawGroups]⟩
  | executed first _ _ ih =>
    obtain ⟨tail, count, exactly⟩ := ih
    rw [rawGroups_one]
    exact ⟨.more (.encoder first) tail, by simp [count],
      by simp [exactly, encoderAccesses, List.filterMap_append]⟩

private theorem scoped_coverage {base : Val} {initial final : Val → Prop} {start finish : Cpu} {count : Nat}
    {events : List Snappy.CompressBlock.X86_64.Access}
    (scope : Snappy.CompressBlock.X86_64.ScopedInvocation base initial start finish count events final) :
    ∀ a, final a → KnownAfter initial events a := by
  induction scope with
  | returned last _ _ _ =>
    intro a touched
    rcases touched with known | wrote
    · exact .inl known
    · exact .inr ((Snappy.CompressBlock.X86_64.Site.writes_exact last.linked).2 (.inl wrote))
  | executed first _ _ _ _ ih =>
    intro a touched
    have result := ih a touched
    rw [← KnownAfter.append]
    rcases result with (known | wrote) | saw
    · exact .inl (.inl known)
    · exact .inl (.inr ((Snappy.CompressBlock.X86_64.Site.writes_exact first.linked).2 (.inl wrote)))
    · exact .inr saw

theorem EncodedBlock.coverage {s : Invocation} {a b : Cpu} {start count groups : Nat}
    {output : ByteArray} {events : List Observation}
    (shape : EncodedBlock s a b start count groups output events) :
    ∃ raw,
      LinkedPath s.place.code a b (rawGroups raw []) ∧ (rawGroups raw []).length = events.length ∧
      encoderAccesses raw = events.flatMap Observation.accesses ∧
      ∀ address, Snappy.CompressBlock.X86_64.ContainsByte
        (Snappy.CompressBlock.X86_64.outputBase a) output.size address →
        KnownAfter (Snappy.CompressBlock.X86_64.InitialKnown a) raw address := by
  obtain ⟨raw, _, _, _, scopedRun, written, _, converted⟩ := shape.measured
  obtain ⟨actual, count, _⟩ := encoder_grouped scopedRun.run
  exact ⟨raw, actual, count, converted.symm, fun a hit => scoped_coverage scopedRun a (written a hit)⟩

end Snappy.FrameCompress.X86_64

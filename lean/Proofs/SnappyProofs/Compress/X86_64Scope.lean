import SnappyProofs.Compress.X86_64Expected
import SnappyProofs.CompressBlock.X86_64Ownership

namespace Snappy.Compress.X86_64

open X86
open Snappy.CompressBlock.X86_64 (Extent Access DataTrace ReadHistory KnownAfter WrittenBytes)

theorem history_at {known : Val → Prop} {first last : List Access} {event : Access}
    (safe : ReadHistory known (first ++ event :: last)) :
    event.dataAllowed (KnownAfter known first) (fun _ => True) := by
  induction first generalizing known with
  | nil =>
    cases safe with
    | next permitted _ =>
      exact (DataTrace.single permitted).weaken (fun _ h => .inl h) (fun _ h => h) _ (by simp)
  | cons e rest ih =>
    cases safe with
    | next _ later =>
      have actual := ih later
      rw [KnownAfter.append] at actual
      exact actual

theorem allowed_on_fetch {s : Invocation} {t : Cpu} {steps : Nat} {trace : List Access}
    (path : Path s.place.code s.cpu t steps trace)
    {start : Val} {width : Nat} (seen : .fetch start width ∈ trace)
    {a : Val} (touch : Access.covers (.fetch start width) a) : FetchByte s a := by
  obtain ⟨i, bounded, rfl⟩ := touch
  rcases path.fetch_extent seen i bounded with wrapper | raw
  · exact ⟨s.place.wrapper, by simp [Placement.codeRegions], wrapper⟩
  · exact ⟨s.place.encoder, by simp [Placement.codeRegions], raw⟩

theorem footprint_from_scope {s : Invocation} {t : Cpu} {steps : Nat} {trace : List Access}
    (path : Path s.place.code s.cpu t steps trace)
    (data : DataTrace (fun a => Borrowed s a ∨ Writable s a) (Writable s) trace)
    (history : ReadHistory (Borrowed s) trace)
    (memory : ∀ a, ¬Writable s a → t.mem.read a = s.cpu.mem.read a) :
    Footprint s {s with cpu := t} trace := by
  have granted (prior tail : List Access) (event : Access)
      (split : trace = prior ++ event :: tail) : Granted s prior event := by
    have member : event ∈ trace := by rw [split]; exact List.mem_append_right _ (by simp)
    intro a touched
    cases event with
    | fetch addr size => exact allowed_on_fetch path member touched
    | retire pc => exact touched
    | write start count =>
      obtain ⟨i, bounded, rfl⟩ := touched
      exact data (.write start count) member i bounded
    | read start count =>
      obtain ⟨i, bounded, rfl⟩ := touched
      rw [split] at history
      have readAllowed := history_at (first := prior) (last := tail) (event := .read start count) history
      have h := readAllowed i bounded
      rcases h with borrowed | written
      · exact .inl borrowed
      · obtain ⟨address, width, stored, covers⟩ := written
        have valid : Access.write address width ∈ trace := by
          rw [split]
          exact List.mem_append_left _ stored
        obtain ⟨lane, fits, eq⟩ := covers
        have grants := data (.write address width) valid lane fits
        exact .inr ⟨eq.symm ▸ grants, .write address width, stored, trivial, ⟨lane, fits, eq⟩⟩
  refine ⟨fun prior event tail => granted prior tail event, memory, ?_⟩
  intro event member other peer
  rintro ⟨a, hit, collision, writes⟩
  obtain ⟨prior, tail, atAccess⟩ := List.append_of_mem member
  have permit := granted prior tail event atAccess a hit
  have separate := peer a collision
  rcases writes with write | outside
  · cases event <;> first | exact separate.1 permit | exact write.elim
  · have independent := separate.2 outside
    cases event with
    | fetch => exact independent.2 permit
    | read =>
      rcases permit with borrowed | writable
      · exact independent.1 borrowed
      · exact separate.1 writable.1
    | write => exact separate.1 permit
    | retire => exact hit

end Snappy.Compress.X86_64

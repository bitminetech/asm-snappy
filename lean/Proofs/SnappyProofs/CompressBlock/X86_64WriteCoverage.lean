import SnappyProofs.CompressBlock.X86_64DataTrace

namespace Snappy.CompressBlock.X86_64

open X86

def WrittenSpan (events : List Access) (base : Val) (size : Nat) : Prop :=
  ∀ address, ContainsByte base size address → WrittenBytes events address

theorem WrittenSpan.zero (events : List Access) (base : Val) : WrittenSpan events base 0 := by
  rintro address ⟨i, hi, _⟩
  exact (Nat.not_lt_zero _ hi).elim

theorem WrittenSpan.of_event {trace : List Access} {base : Val} {size : Nat}
    (event : .write base size ∈ trace) : WrittenSpan trace base size :=
  fun _ touched => ⟨base, size, event, touched⟩

theorem WrittenSpan.prepend {before trace : List Access} {base : Val} {size : Nat}
    (written : WrittenSpan trace base size) : WrittenSpan (before ++ trace) base size :=
  fun address inside => WrittenBytes.append.mpr (.inr (written address inside))

theorem WrittenSpan.followed {trace suffix : List Access} {base : Val} {size : Nat}
    (written : WrittenSpan trace base size) : WrittenSpan (trace ++ suffix) base size :=
  fun address inside => WrittenBytes.append.mpr (.inl (written address inside))

theorem WrittenSpan.append {first last : List Access} {base : Val} {start length : Nat}
    (head : WrittenSpan first base start) (tail : WrittenSpan last (base + BitVec.ofNat 64 start) length) :
    WrittenSpan (first ++ last) base (start + length) := by
  rintro address ⟨i, hi, eq⟩
  by_cases early : i < start
  · exact WrittenBytes.append.mpr (.inl (head address ⟨i, early, eq⟩))
  · apply WrittenBytes.append.mpr
    apply Or.inr
    apply tail
    refine ⟨i - start, by omega, ?_⟩
    rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat, Nat.add_sub_of_le (by omega : start ≤ i)]
    exact eq

theorem WrittenSpan.appendOutput {first last : List Access} {output : Val} {a b c : Nat}
    (head : WrittenSpan first (output + BitVec.ofNat 64 a) (b - a))
    (tail : WrittenSpan last (output + BitVec.ofNat 64 b) (c - b))
    (grown : a ≤ b) (final : b ≤ c) :
    WrittenSpan (first ++ last) (output + BitVec.ofNat 64 a) (c - a) := by
  have address : output + BitVec.ofNat 64 b = output + BitVec.ofNat 64 a + BitVec.ofNat 64 (b - a) := by
    rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat, Nat.add_sub_of_le grown]
  rw [address] at tail
  have covered := head.append tail
  rwa [show b - a + (c - b) = c - a by omega] at covered

set_option linter.unusedSimpArgs false in
theorem write_observed {site : Site} {s t : Cpu} {size : Size} {destination : Ea} {source : Operand}
    (stored : site.instruction.op = .mov size (.mem destination) source) :
    WrittenSpan (site.observation s t) (destination.addr s (s.rip + BitVec.ofNat 64 site.instruction.len)) size.bytes := by
  apply WrittenSpan.of_event
  unfold Site.observation Site.dataAccesses
  rw [stored]
  exact List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_singleton.mpr rfl)))

end Snappy.CompressBlock.X86_64

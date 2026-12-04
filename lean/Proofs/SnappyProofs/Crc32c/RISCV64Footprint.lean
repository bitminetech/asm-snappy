import SnappyProofs.Crc32c.RISCV64Complete

noncomputable section

namespace Snappy.Crc32c.RISCV64

open LeanRV64D LeanRV64D.Functions
open SnappyProofs.RISCV64Scalar

def Region (base : Addr) (len : Nat) (address : Addr) : Prop :=
  ∃ i < len, address = base + BitVec.ofNat 64 i

def ReadOwned (memory : Memory) (initial : CPU) (address : Addr) : Prop :=
  Region (initial.reg 10) 16 address ∨
  Region (payloadStart memory initial) (payloadCount memory initial).toNat address ∨
  Region (tableStart initial) 1024 address

def Within (grant : Addr → Prop) (access : Addr × Nat) : Prop :=
  ∀ i < access.2, grant (access.1 + BitVec.ofNat 64 i)

structure EventWithin (memory : Memory) (s : CPU) (event : Event) : Prop where
  fetch : ∀ access ∈ event.fetch, Within (ImageByte s.pc) access
  reads : ∀ access ∈ event.reads, Within (ReadOwned memory s) access
  writes : ∀ access ∈ event.writes, Within (Region (s.reg 11) 8) access

private theorem code_offset {site : Site} (known : site ∈ sites) : site.offset < 97 := by
  have all : ∀ i : Fin sites.length, (slot i).offset < 97 := by decide +kernel
  obtain ⟨i, hi, row⟩ := List.getElem_of_mem known
  exact row ▸ all ⟨i, hi⟩

private theorem span {base : Addr} {len offset width : Nat} (fits : offset + width ≤ len) :
    Within (Region base len) (base + BitVec.ofNat 64 offset, width) := by
  intro i limit
  refine ⟨offset + i, by omega, ?_⟩
  rw [BitVec.ofNat_add, BitVec.add_assoc]

private theorem fetch_owned (base : Addr) (site : Site) (known : site ∈ sites)
    (access : Addr × Nat) (member : access ∈ fetchGranules (base + BitVec.ofNat 64 site.offset) site.encoding) :
    Within (ImageByte base) access := by
  have offset := code_offset known
  unfold fetchGranules at member
  split at member
  · obtain rfl := List.mem_singleton.mp member
    exact span (by omega)
  · split at member
    · obtain rfl := List.mem_singleton.mp member
      exact span (by omega)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl
      · exact span (by omega)
      · rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat]
        exact span (by omega)

private theorem event_owned (memory : Memory) (s : CPU) (site : Site) (known : site ∈ sites)
    (reads writes : List (Addr × Nat))
    (input : ∀ a ∈ reads, Within (ReadOwned memory s) a)
    (output : ∀ a ∈ writes, Within (Region (s.reg 11) 8) a) :
    EventWithin memory s (siteEvent s.pc site reads writes) :=
  ⟨fun a found => fetch_owned s.pc site known a found, input, output⟩

private theorem ordinary {memory : Memory} {s : CPU} {ev : Event} {path : List Site}
    (known : KnownSites path) (inTrace : ev ∈ path.map (siteEvent s.pc ·)) :
    EventWithin memory s ev := by
  obtain ⟨site, row, equal⟩ := List.mem_map.mp inTrace
  rw [← equal]
  exact event_owned memory s site (known site row) [] [] (by simp) (by simp)

private theorem header_access (memory : Memory) (s : CPU) (site : Site) (known : site ∈ sites)
    (off : Nat) (fits : off + 8 ≤ 16) :
    EventWithin memory s (siteEvent s.pc site [(s.reg 10 + BitVec.ofNat 64 off, 8)]) := by
  apply event_owned memory s site known
  · intro a member
    obtain rfl := List.mem_singleton.mp member
    intro i hi
    exact .inl (span fits i hi)
  · simp

private theorem from_setup {memory : Memory} {s : CPU} {ev : Event}
    (member : ev ∈ setupEvents s) : EventWithin memory s ev := by
  unfold setupEvents at member
  rw [List.mem_append] at member
  rcases member with descriptors | execution
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at descriptors
    rcases descriptors with rfl | rfl
    · simpa only [BitVec.add_zero] using header_access memory s
        (slot ⟨0, by decide⟩) (slot_mem _) 0 (by decide)
    · exact header_access memory s (slot ⟨1, by decide⟩) (slot_mem _) 8 (by decide)
  · exact ordinary (fun _ h => List.mem_of_mem_drop (List.mem_of_mem_take h)) execution

private theorem from_body {memory : Memory} {s : CPU} {ev : Event} {offset : Nat} {index : Fin 256}
    (fits : offset < (payloadCount memory s).toNat)
    (member : ev ∈ bodyEvents s.pc (payloadStart memory s + BitVec.ofNat 64 offset) index) :
    EventWithin memory s ev := by
  simp only [bodyEvents, List.mem_append, List.mem_singleton] at member
  rcases member with rfl | select | rfl | update | rfl
  · apply event_owned memory s _ (slot_mem _)
    · intro a member
      obtain rfl := List.mem_singleton.mp member
      intro i hi
      have bound : offset + 1 ≤ (payloadCount memory s).toNat := by omega
      exact .inr (.inl (span bound i hi))
    · simp
  · exact ordinary (fun _ h => List.mem_of_mem_drop (List.mem_of_mem_take h)) select
  · apply event_owned memory s _ (slot_mem _)
    · intro a member
      obtain rfl := List.mem_singleton.mp member
      intro i hi
      have bound : 4 * index.val + 4 ≤ 1024 := by have h := index.isLt; omega
      exact .inr (.inr (span bound i hi))
    · simp
  · exact ordinary (fun _ h => List.mem_of_mem_drop (List.mem_of_mem_take h)) update
  · exact event_owned memory s _ (slot_mem _) [] [] (by simp) (by simp)

private theorem from_guard {memory : Memory} {s : CPU} {ev : Event}
    (member : ev ∈ guardEvents s.pc) : EventWithin memory s ev := by
  obtain rfl := List.mem_singleton.mp member
  exact event_owned memory s _ (slot_mem _) [] [] (by simp) (by simp)

private theorem from_loop {memory : Memory} {s : CPU} {ev : Event} {offset : Nat}
    {word : Word} {bytes : List UInt8} (fits : offset + bytes.length ≤ (payloadCount memory s).toNat)
    (member : ev ∈ loopEvents s.pc (payloadStart memory s + BitVec.ofNat 64 offset) word bytes) :
    EventWithin memory s ev := by
  induction bytes generalizing offset word with
  | nil => exact from_guard member
  | cons byte rest ih =>
    simp only [loopEvents, List.mem_append] at member
    rcases member with test | body | tail
    · exact from_guard test
    · exact from_body (by simp only [List.length_cons] at fits; omega) body
    · apply ih (offset := offset + 1) (word := SnappyProofs.Crc32c.linkedTableStep word byte)
      · simp only [List.length_cons] at fits
        omega
      · rw [BitVec.ofNat_add, ← BitVec.add_assoc]
        exact tail

private theorem from_suffix {memory : Memory} {s : CPU} {ev : Event}
    (member : ev ∈ suffixEvents s.pc (s.reg 11)) : EventWithin memory s ev := by
  simp only [suffixEvents, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with mask | rfl | rfl | rfl
  · exact ordinary (fun _ h => List.mem_of_mem_drop (List.mem_of_mem_take h)) mask
  · apply event_owned memory s _ (slot_mem _)
    · simp
    · intro a member
      obtain rfl := List.mem_singleton.mp member
      exact fun i within => ⟨i, within, rfl⟩
  · exact event_owned memory s _ (slot_mem _) [] [] (by simp) (by simp)
  · exact event_owned memory s _ (slot_mem _) [] [] (by simp) (by simp)

theorem observed_owned {m : RegisterMachine} {memory : Memory} {s : CPU} {bytes : ByteArray}
    {ev : Event} (entry : CallInput m memory s bytes) (member : ev ∈ schedule memory s bytes) :
    EventWithin memory s ev := by
  simp only [schedule, List.mem_append] at member
  rcases member with setup | loop | suffix
  · exact from_setup setup
  · apply from_loop (offset := 0) (word := 0xffffffff#32)
    · simp only [Nat.zero_add]
      exact Nat.le_of_eq entry.extent
    · simpa only [BitVec.add_zero] using loop
  · exact from_suffix suffix

end Snappy.Crc32c.RISCV64

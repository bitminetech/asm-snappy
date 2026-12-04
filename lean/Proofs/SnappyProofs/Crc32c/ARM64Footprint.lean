import SnappyProofs.Crc32c.ARM64Call
import SnappyProofs.ARM64Memory

namespace Snappy.Crc32c.ARM64

open Arm64

def Region (base : Addr) (size : Nat) (addr : Addr) : Prop :=
  ∃ i < size, addr = base + BitVec.ofNat 64 i

def codeByte (s : State) : Addr → Prop := Region s.pc 80

def tableByte (s : State) : Addr → Prop :=
  Region (s.pc + BitVec.ofNat 64 tableOffset) 1024

def descriptorByte (s : State) : Addr → Prop := Region (descriptor s) 16

def payloadByteOwned (s : State) : Addr → Prop := Region (cursor s) (count s).toNat

def outputByte (s : State) : Addr → Prop := Region (output s) 8

def readByteOwned (s : State) (addr : Addr) : Prop :=
  codeByte s addr ∨ tableByte s addr ∨ descriptorByte s addr ∨ payloadByteOwned s addr

def Within (gives : Addr → Prop) (access : Access) : Prop :=
  ∀ addr, Region access.addr access.size addr → gives addr

structure EventWithin (s : State) (event : Event) : Prop where
  code : Within (codeByte s) ⟨event.pc, 4⟩
  reads : ∀ access ∈ event.reads, Within (readByteOwned s) access
  writes : ∀ access ∈ event.writes, Within (outputByte s) access

private theorem subregion {base addr : Addr} {offset width size : Nat}
    (bound : offset + width ≤ size)
    (touched : Region (base + BitVec.ofNat 64 offset) width addr) : Region base size addr := by
  obtain ⟨i, hi, loc⟩ := touched
  refine ⟨offset + i, by omega, ?_⟩
  rw [loc, BitVec.ofNat_add, BitVec.add_assoc]

private theorem instruction_granted (s : State) (sp : Addr) (offset : Nat)
    (fits : offset + 4 ≤ 80)
    (reads writes : List Access)
    (inputs : ∀ a ∈ reads, Within (readByteOwned s) a)
    (outputs : ∀ a ∈ writes, Within (outputByte s) a) :
    EventWithin s (site s.pc (BitVec.ofNat 64 offset) sp reads writes) :=
  ⟨fun _ region => subregion fits region, inputs, outputs⟩

private theorem ordinary_instruction (s : State) (sp : Addr) (offset : Nat)
    (fits : offset + 4 ≤ 80) :
    EventWithin s (site s.pc (BitVec.ofNat 64 offset) sp) :=
  instruction_granted s sp offset fits [] [] (by simp) (by simp)

private theorem descriptor_grant (s : State) (sp : Addr) :
    EventWithin s (site s.pc 0 sp [⟨descriptor s, 8⟩, ⟨descriptor s + 8#64, 8⟩]) := by
  apply instruction_granted s sp 0 (by decide)
  · intro a member addr touched
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl
    · exact .inr (.inr (.inl (by
        apply subregion (offset := 0) (width := 8) (by decide)
        simpa only [BitVec.add_zero] using touched)))
    · exact .inr (.inr (.inl (subregion (offset := 8) (width := 8) (by decide) touched)))
  · simp

private theorem output_grant (s : State) (sp : Addr) :
    EventWithin s (site s.pc 68 sp [] [⟨output s, 8⟩]) := by
  apply instruction_granted s sp 68 (by decide)
  · simp
  · intro a member
    obtain rfl := List.mem_singleton.mp member
    exact fun _ touched => touched

private theorem prologue_grants {s : State} {e : Event} (member : e ∈ entryEvents s.pc s.sp (descriptor s)) :
    EventWithin s e := by
  simp only [entryEvents, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl
  · exact descriptor_grant s s.sp
  · exact ordinary_instruction s s.sp 4 (by decide)
  · exact ordinary_instruction s s.sp 8 (by decide)
  · exact ordinary_instruction s s.sp 12 (by decide)

private theorem suffix_grants {s : State} {e : Event} (member : e ∈ returnEvents s.pc s.sp (output s)) :
    EventWithin s e := by
  simp only [returnEvents, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ordinary_instruction s s.sp 48 (by decide)
  · exact ordinary_instruction s s.sp 52 (by decide)
  · exact ordinary_instruction s s.sp 56 (by decide)
  · exact ordinary_instruction s s.sp 60 (by decide)
  · exact ordinary_instruction s s.sp 64 (by decide)
  · exact output_grant s s.sp
  · exact ordinary_instruction s s.sp 72 (by decide)
  · exact ordinary_instruction s s.sp 76 (by decide)

private theorem byte_grant (s : State) (sp : Addr) (i : Nat)
    (inInput : i < (count s).toNat) :
    EventWithin s (site s.pc 24 sp [⟨cursor s + BitVec.ofNat 64 i, 1⟩]) := by
  apply instruction_granted s sp 24 (by decide)
  · intro a member addr touched
    obtain rfl := List.mem_singleton.mp member
    have bound : i + 1 ≤ (count s).toNat := by omega
    exact .inr (.inr (.inr (subregion bound touched)))
  · simp

private theorem lookup_grant (s : State) (sp : Addr) (index : BitVec 8) :
    EventWithin s
      (site s.pc 36 sp [⟨s.pc + BitVec.ofNat 64 tableOffset + (index.setWidth 64 <<< 2), 4⟩]) := by
  apply instruction_granted s sp 36 (by decide)
  · intro a member addr touched
    obtain rfl := List.mem_singleton.mp member
    have offset : index.setWidth 64 <<< 2 = BitVec.ofNat 64 (4 * index.toNat) := by
      apply BitVec.eq_of_toNat_eq
      simp [BitVec.toNat_setWidth_of_le (by decide : 8 ≤ 64), Nat.shiftLeft_eq, Nat.mul_comm]
    change Region (s.pc + BitVec.ofNat 64 tableOffset + (index.setWidth 64 <<< 2)) 4 addr at touched
    rw [offset] at touched
    exact .inr (.inl (subregion (by have h := index.isLt; omega) touched))
  · simp

private theorem body_grants {s : State} {sp : Addr} {e : Event} {i : Nat} {index : BitVec 8}
    (inInput : i < (count s).toNat)
    (member : e ∈ bodyEvents s.pc sp (cursor s + BitVec.ofNat 64 i) index) :
    EventWithin s e := by
  simp only [bodyEvents, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl
  · exact byte_grant s sp i inInput
  · exact ordinary_instruction s sp 28 (by decide)
  · exact ordinary_instruction s sp 32 (by decide)
  · exact lookup_grant s sp index
  · exact ordinary_instruction s sp 40 (by decide)
  · exact ordinary_instruction s sp 44 (by decide)

private theorem loop_grants {s : State} {sp : Addr} {bytes : List UInt8} {i : Nat}
    {acc : BitVec 32} {e : Event}
    (fits : i + bytes.length ≤ (count s).toNat)
    (member : e ∈ loopEvents s.pc sp (cursor s + BitVec.ofNat 64 i) acc bytes) :
    EventWithin s e := by
  induction bytes generalizing i acc with
  | nil =>
    simp only [loopEvents, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl
    · exact ordinary_instruction s sp 16 (by decide)
    · exact ordinary_instruction s sp 20 (by decide)
  | cons byte rest ih =>
    simp only [loopEvents, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with ((rfl | rfl) | inBody) | duringRest
    · exact ordinary_instruction s sp 16 (by decide)
    · exact ordinary_instruction s sp 20 (by decide)
    · exact body_grants (by simp only [List.length_cons] at fits; omega) inBody
    · apply ih (i := i + 1) (acc := SnappyProofs.Crc32c.linkedTableStep acc byte)
      · simp only [List.length_cons] at fits
        omega
      · rw [BitVec.ofNat_add, ← BitVec.add_assoc]
        exact duringRest

theorem observed_grants {s : State} {bytes : ByteArray} {e : Event}
    (entry : CallInput s bytes) (member : e ∈ schedule s bytes) : EventWithin s e := by
  simp only [schedule, List.mem_append] at member
  rcases member with head | during | tail
  · exact prologue_grants head
  · apply loop_grants (i := 0) (sp := s.sp) (acc := 0xffffffff#32)
    · simp only [Nat.zero_add]
      exact Nat.le_of_eq entry.extent
    · simpa only [BitVec.add_zero] using during
  · exact suffix_grants tail

theorem memory_frame {s final : State} {bytes : ByteArray} {trace : List Event}
    (result : CallResult s final bytes trace) {addr : Addr} (outside : ¬outputByte s addr) :
    final.mem.cells addr = s.mem.cells addr := by
  rw [result.mem]
  exact SnappyProofs.ARM64Memory.write64_cells_outside s.mem (output s) addr _ fun i hi located =>
    outside ⟨i, hi, located⟩

end Snappy.Crc32c.ARM64

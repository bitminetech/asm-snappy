import SnappyProofs.Crc32c.X86_64Call

namespace Snappy.Crc32c.X86_64

open X86

def codeByte (s : Cpu) : Val → Prop := Region s.rip 68

def tableByte (s : Cpu) : Val → Prop :=
  Region (s.rip + BitVec.ofNat 64 tableOffset) 1024

def descriptorByte (s : Cpu) : Val → Prop := Region s.regs.rdi 16

def payloadByteOwned (s : Cpu) : Val → Prop := Region (startWord s) (lengthWord s).toNat

def stackByte (s : Cpu) : Val → Prop := Region s.regs.rsp 8

def outputByte (s : Cpu) : Val → Prop := Region s.regs.rsi 8

def readByteOwned (s : Cpu) (addr : Val) : Prop :=
  tableByte s addr ∨ descriptorByte s addr ∨ payloadByteOwned s addr ∨ stackByte s addr

def Within (gives : Val → Prop) (access : Access) : Prop :=
  ∀ addr, Region access.address access.width addr → gives addr

structure EventWithin (s : Cpu) (event : Event) : Prop where
  fetch : Within (codeByte s) event.fetch
  reads : ∀ access ∈ event.reads, Within (readByteOwned s) access
  writes : ∀ access ∈ event.writes, Within (outputByte s) access

private theorem subregion {base addr : Val} {offset width size : Nat}
    (bound : offset + width ≤ size)
    (touched : Region (base + BitVec.ofNat 64 offset) width addr) : Region base size addr := by
  obtain ⟨i, hi, loc⟩ := touched
  refine ⟨offset + i, by omega, ?_⟩
  rw [loc, BitVec.ofNat_add, BitVec.add_assoc]

private theorem instruction_granted (s : Cpu) (sp : Val) (offset width : Nat)
    (fits : offset + width ≤ 68)
    (reads writes : List Access)
    (inputs : ∀ a ∈ reads, Within (readByteOwned s) a)
    (outputs : ∀ a ∈ writes, Within (outputByte s) a) :
    EventWithin s (siteEvent s.rip sp offset width reads writes) :=
  ⟨fun _ region => subregion fits region, inputs, outputs⟩

private theorem ordinary_instruction (s : Cpu) (sp : Val) (offset width : Nat)
    (fits : offset + width ≤ 68) :
    EventWithin s (siteEvent s.rip sp offset width) :=
  instruction_granted s sp offset width fits [] [] (by simp) (by simp)

private theorem descriptor_grant (s : Cpu) (sp : Val) (site width offset : Nat)
    (fitsCode : site + width ≤ 68) (fitsHeader : offset + 8 ≤ 16) :
    EventWithin s (siteEvent s.rip sp site width [⟨s.regs.rdi + BitVec.ofNat 64 offset, 8⟩]) := by
  apply instruction_granted s sp site width fitsCode
  · intro a member addr touched
    obtain rfl := List.mem_singleton.mp member
    exact .inr (.inl (subregion fitsHeader touched))
  · simp

private theorem output_grant (s : Cpu) (sp : Val) :
    EventWithin s (siteEvent s.rip sp 62 3 [] [⟨s.regs.rsi, 8⟩]) := by
  apply instruction_granted s sp 62 3 (by decide)
  · simp
  · intro a member
    obtain rfl := List.mem_singleton.mp member
    exact fun _ touched => touched

private theorem return_grant (s : Cpu) :
    EventWithin s (siteEvent s.rip s.regs.rsp 67 1 [⟨s.regs.rsp, 8⟩]) := by
  apply instruction_granted s s.regs.rsp 67 1 (by decide)
  · intro a member
    obtain rfl := List.mem_singleton.mp member
    exact fun _ touched => .inr (.inr (.inr touched))
  · simp

private theorem prologue_grants {s : Cpu} {e : Event}
    (member : e ∈ entryEvents s.rip s.regs.rsp s.regs.rdi) : EventWithin s e := by
  simp only [entryEvents, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl
  · simpa only [BitVec.add_zero] using descriptor_grant s s.regs.rsp 0 3 0 (by decide) (by decide)
  · exact descriptor_grant s s.regs.rsp 3 4 8 (by decide) (by decide)
  · exact ordinary_instruction s s.regs.rsp 7 3 (by decide)
  · exact ordinary_instruction s s.regs.rsp 10 7 (by decide)
  · exact ordinary_instruction s s.regs.rsp 17 5 (by decide)

private theorem suffix_grants {s : Cpu} {e : Event}
    (member : e ∈ suffixEvents s.rip s.regs.rsp s.regs.rsi) : EventWithin s e := by
  simp only [suffixEvents, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ordinary_instruction s s.regs.rsp 52 2 (by decide)
  · exact ordinary_instruction s s.regs.rsp 54 3 (by decide)
  · exact ordinary_instruction s s.regs.rsp 57 5 (by decide)
  · exact output_grant s s.regs.rsp
  · exact ordinary_instruction s s.regs.rsp 65 2 (by decide)
  · exact return_grant s

private theorem byte_grant (s : Cpu) (sp : Val) (i : Nat)
    (inInput : i < (lengthWord s).toNat) :
    EventWithin s (siteEvent s.rip sp 27 3 [⟨startWord s + BitVec.ofNat 64 i, 1⟩]) := by
  apply instruction_granted s sp 27 3 (by decide)
  · intro a member addr touched
    obtain rfl := List.mem_singleton.mp member
    have bound : i + 1 ≤ (lengthWord s).toNat := by omega
    exact .inr (.inr (.inl (subregion bound touched)))
  · simp

private theorem lookup_grant (s : Cpu) (sp : Val) (index : BitVec 8) :
    EventWithin s
      (siteEvent s.rip sp 41 4 [⟨s.rip + BitVec.ofNat 64 tableOffset + index.setWidth 64 * 4#64, 4⟩]) := by
  apply instruction_granted s sp 41 4 (by decide)
  · intro a member addr touched
    obtain rfl := List.mem_singleton.mp member
    have offset : index.setWidth 64 * 4#64 = BitVec.ofNat 64 (4 * index.toNat) := by
      apply BitVec.eq_of_toNat_eq
      simp [BitVec.toNat_setWidth_of_le (by decide : 8 ≤ 64), BitVec.toNat_mul, Nat.mul_comm]
    change Region (s.rip + BitVec.ofNat 64 tableOffset + index.setWidth 64 * 4#64) 4 addr at touched
    rw [offset] at touched
    have bound : 4 * index.toNat + 4 ≤ 1024 := by have h := index.isLt; omega
    exact .inl (subregion bound touched)
  · simp

private theorem body_grants {s : Cpu} {sp : Val} {e : Event} {i : Nat} {index : BitVec 8}
    (inInput : i < (lengthWord s).toNat)
    (member : e ∈ bodyEvents s.rip sp (startWord s + BitVec.ofNat 64 i) index) :
    EventWithin s e := by
  simp only [bodyEvents, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact byte_grant s sp i inInput
  · exact ordinary_instruction s sp 30 3 (by decide)
  · exact ordinary_instruction s sp 33 2 (by decide)
  · exact ordinary_instruction s sp 35 6 (by decide)
  · exact lookup_grant s sp index
  · exact ordinary_instruction s sp 45 3 (by decide)
  · exact ordinary_instruction s sp 48 2 (by decide)
  · exact ordinary_instruction s sp 50 2 (by decide)

private theorem guard_grants {s : Cpu} {sp : Val} {e : Event}
    (member : e ∈ guardEvents s.rip sp) : EventWithin s e := by
  simp only [guardEvents, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl
  · exact ordinary_instruction s sp 22 3 (by decide)
  · exact ordinary_instruction s sp 25 2 (by decide)

private theorem loop_grants {s : Cpu} {sp : Val} {bytes : List UInt8} {i : Nat}
    {acc : Word} {e : Event}
    (fits : i + bytes.length ≤ (lengthWord s).toNat)
    (member : e ∈ loopEvents s.rip sp (startWord s + BitVec.ofNat 64 i) acc bytes) :
    EventWithin s e := by
  induction bytes generalizing i acc with
  | nil => exact guard_grants member
  | cons byte rest ih =>
    simp only [loopEvents, List.mem_append] at member
    rcases member with (atGuard | inBody) | duringRest
    · exact guard_grants atGuard
    · exact body_grants (by simp only [List.length_cons] at fits; omega) inBody
    · apply ih (i := i + 1) (acc := SnappyProofs.Crc32c.linkedTableStep acc byte)
      · simp only [List.length_cons] at fits
        omega
      · rw [BitVec.ofNat_add, ← BitVec.add_assoc]
        exact duringRest

theorem observed_grants {s : Cpu} {bytes : ByteArray} {e : Event}
    (entry : CallInput s bytes) (member : e ∈ schedule s bytes) : EventWithin s e := by
  simp only [schedule, List.mem_append] at member
  rcases member with head | during | tail
  · exact prologue_grants head
  · apply loop_grants (i := 0) (sp := s.regs.rsp) (acc := 0xffffffff#32)
    · simp only [Nat.zero_add]
      exact Nat.le_of_eq entry.extent
    · simpa only [BitVec.add_zero] using during
  · exact suffix_grants tail

theorem memory_frame {s final : Cpu} {bytes : ByteArray} {trace : List Event}
    (result : CallResult s final bytes trace) {addr : Val} (outside : ¬outputByte s addr) :
    final.mem.read addr = s.mem.read addr := by
  rw [result.mem]
  exact write_outside s.mem s.regs.rsi _ addr 8 outside

end Snappy.Crc32c.X86_64

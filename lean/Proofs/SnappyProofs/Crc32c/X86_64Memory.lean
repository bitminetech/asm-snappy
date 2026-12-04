import SnappyProofs.Crc32c.X86_64Image

namespace Snappy.Crc32c.X86_64

open X86

def Region (base : Val) (size : Nat) (addr : Val) : Prop :=
  ∃ offset < size, addr = base + BitVec.ofNat 64 offset

theorem write_outside (memory : Mem) (dest value addr : Val) (length : Nat)
    (outside : ¬Region dest length addr) :
    (memory.writeN dest value length).read addr = memory.read addr := by
  induction length generalizing memory dest value with
  | zero => rfl
  | succ length ih =>
    have tail : ¬Region (dest + 1#64) length addr := by
      intro inner
      obtain ⟨i, size, location⟩ := inner
      apply outside
      refine ⟨1 + i, by omega, ?_⟩
      rw [location, BitVec.ofNat_add, BitVec.add_assoc]
    have first : addr ≠ dest := by
      intro location
      apply outside
      exact ⟨0, by omega, by simpa using location⟩
    change ((memory.write dest (value.setWidth 8)).writeN
      (dest + 1#64) (value >>> 8) length).read addr = _
    rw [ih _ _ _ tail]
    exact Mem.read_write_ne _ _ _ _ first

theorem write_inside (memory : Mem) (dest value : Val) (length i : Nat)
    (inside : i < length) (fits : length ≤ 8) :
    (memory.writeN dest value length).read (dest + BitVec.ofNat 64 i) =
      (value >>> (8 * i)).setWidth 8 := by
  induction length generalizing memory dest value i with
  | zero => omega
  | succ length ih =>
    change ((memory.write dest (value.setWidth 8)).writeN
      (dest + 1#64) (value >>> 8) length).read (dest + BitVec.ofNat 64 i) = _
    cases i with
    | zero =>
      have apart : ¬Region (dest + 1#64) length (dest + 0#64) := by
        intro inner
        obtain ⟨offset, bound, location⟩ := inner
        rw [BitVec.add_assoc] at location
        change dest + BitVec.ofNat 64 0 = dest + (BitVec.ofNat 64 1 + BitVec.ofNat 64 offset) at location
        rw [BitVec.ofNat_add_ofNat] at location
        have difference := congrArg BitVec.toNat ((BitVec.add_right_inj dest).mp location)
        change 0 = (1 + offset) % 2^64 at difference
        rw [Nat.mod_eq_of_lt (by omega)] at difference
        omega
      rw [write_outside _ _ _ _ _ apart]
      simp [Mem.read_write_same]
    | succ i =>
      have location : dest + BitVec.ofNat 64 (i + 1) = (dest + 1#64) + BitVec.ofNat 64 i := by
        rw [Nat.add_comm i 1, BitVec.ofNat_add, BitVec.add_assoc]
      rw [location, ih _ _ _ i (by omega) (by omega), ← BitVec.shiftRight_add]
      congr 2
      omega

private theorem site_extent : ∀ (i : Fin sites.length),
    sites[i.val]!.offset + sites[i.val]!.bytes.length ≤ 68 := by
  decide +kernel

private theorem image_byte (site : Site) (member : site ∈ sites) (i : Nat) (fits : i < site.bytes.length)
    (base : Val) : Region base 68 (base + BitVec.ofNat 64 site.offset + BitVec.ofNat 64 i) := by
  obtain ⟨index, bound, same⟩ := List.getElem_of_mem member
  have extent := site_extent ⟨index, bound⟩
  change sites[index]!.offset + sites[index]!.bytes.length ≤ 68 at extent
  rw [getElem!_pos sites index bound, same] at extent
  exact ⟨site.offset + i, by omega, by rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat]⟩

def SeparateOutput (dest base : Val) (size : Nat) : Prop :=
  ∀ addr, Region base size addr → ¬Region dest 8 addr

theorem image_after_store {base dest value : Val} {memory : Mem} (image : ImageLoaded base memory)
    (codeApart : SeparateOutput dest base 68)
    (tableApart : SeparateOutput dest (base + BitVec.ofNat 64 tableOffset) 1024) :
    ImageLoaded base (memory.writeSize .q dest value) := by
  constructor
  · intro site member
    calc
      _ = Site.bytesAt memory (base + BitVec.ofNat 64 site.offset) site.bytes.length := by
        unfold Site.bytesAt
        apply List.map_congr_left
        intro i within
        rw [List.mem_range] at within
        let addr := base + BitVec.ofNat 64 site.offset + BitVec.ofNat 64 i
        change UInt8.ofBitVec ((memory.writeN dest value 8).read addr) = UInt8.ofBitVec (memory.read addr)
        rw [write_outside _ _ _ _ _ (codeApart addr (image_byte site member i within base))]
      _ = _ := image.code site member
  · intro index
    rw [← image.table index]
    apply Mem.readN_congr
    intro i within
    apply write_outside
    apply tableApart
    change i < 4 at within
    have bound := index.isLt
    refine ⟨4 * index.val + i, by omega, ?_⟩
    rw [BitVec.ofNat_add, BitVec.ofNat_add, BitVec.add_assoc, BitVec.add_assoc, BitVec.add_assoc]

theorem return_word_after_store {dest stack value : Val} {memory : Mem}
    (separated : SeparateOutput dest stack 8) :
    (memory.writeSize .q dest value).readSize .q stack = memory.readSize .q stack := by
  apply Mem.readN_congr
  intro i within
  apply write_outside
  exact separated _ ⟨i, within, rfl⟩

end Snappy.Crc32c.X86_64

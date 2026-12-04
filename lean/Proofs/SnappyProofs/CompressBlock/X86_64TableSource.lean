import SnappyProofs.CompressBlock.X86_64ProbeStep
import SnappyProofs.CompressBlock.X86_64RehashWindowBytes

namespace Snappy.CompressBlock.X86_64

open X86

def TableSourceSeparate (source table : Val) (length slots : Nat) : Prop :=
  ∀ i < length, OutsideTable table slots (source + BitVec.ofNat 64 i)

theorem OutsideTableFrame.source_word {m n : Mem} {source table : Val} {length slots : Nat}
    (frame : OutsideTableFrame table slots m n) (apart : TableSourceSeparate source table length slots)
    (size : Size) (start : Nat) (inside : start + size.bytes ≤ length) :
    n.readSize size (source + BitVec.ofNat 64 start) = m.readSize size (source + BitVec.ofNat 64 start) := by
  apply Mem.readN_congr
  intro i byte
  rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat]
  exact frame _ (apart _ (by omega))

theorem OutsideTableFrame.source_dword {m n : Mem} {source table pos : Val} {length slots : Nat}
    (frame : OutsideTableFrame table slots m n) (apart : TableSourceSeparate source table length slots)
    (inside : pos.toNat + 4 ≤ length) :
    sourceDword n source pos = sourceDword m source pos := by
  have actual := frame.source_word apart .d pos.toNat inside
  rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq] at actual

theorem table_write_frame {m : Mem} {table value : Val} {slots index : Nat} (mapped : index < slots) :
    OutsideTableFrame table slots m (m.writeSize .w (tableEntry table index) value) :=
  fun location outside => preserve_read_outside_writeN m _ location value 2 (outside index mapped)

end Snappy.CompressBlock.X86_64

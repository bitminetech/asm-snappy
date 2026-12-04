import SnappyProofs.CompressBlock.RISCV64ProbeWords
import SnappyProofs.CompressBlock.RISCV64TableContents

noncomputable section

namespace Snappy.CompressBlock.RISCV64

open SnappyProofs.RISCV64Scalar
open Snappy.Compress.RISCV64.Encoder

set_option maxRecDepth 65536
set_option maxHeartbeats 11000000

theorem publicLength {left right : Call} (shared : PublicEq left right) : left.input.length = right.input.length :=
  congrArg List.length shared.input

theorem sourceByte_public {left right : Call} (leftEntry : Entry image left) (rightEntry : Entry image right)
    (shared : PublicEq left right) {position : Nat} (inside : position < left.input.length) :
    left.memory.read8 (left.source + BitVec.ofNat 64 position) =
      right.memory.read8 (right.source + BitVec.ofNat 64 position) := by
  let byte := left.input[position]
  have found : left.input[position]? = some byte := List.getElem?_eq_some_iff.mpr ⟨inside, rfl⟩
  have matching : right.input[position]? = some byte := by rwa [← shared.input]
  exact (leftEntry.bytes position byte found).trans (rightEntry.bytes position byte matching).symm

theorem sourceWord_public {left right : Call} (leftEntry : Entry image left) (rightEntry : Entry image right)
    (shared : PublicEq left right) {position : Nat} (inside : position + 4 ≤ left.input.length) :
    wordAt left position = wordAt right position := by
  have byte (i : Nat) (fits : i < 4) :
      left.memory.read8 (left.source + BitVec.ofNat 64 position + BitVec.ofNat 64 i) =
        right.memory.read8 (right.source + BitVec.ofNat 64 position + BitVec.ofNat 64 i) := by
    rw [BitVec.add_assoc, BitVec.add_assoc, BitVec.ofNat_add_ofNat]
    exact sourceByte_public leftEntry rightEntry shared (by omega)
  simp only [wordAt, Arm64.Memory.read32, byte 0 (by decide), byte 1 (by decide), byte 2 (by decide), byte 3 (by decide)]

def TableValuesAgree (left right : Call) (before after : Memory) (level : Nat) : Prop :=
  ∀ i < tableCapacity level, before.read16 (tableSlot left i) = after.read16 (tableSlot right i)

def updateSlot (start : Call) (memory : Memory) (index position : Nat) : Memory :=
  writeByteList memory (storeBytes (n := 2) (tableSlot start index) (BitVec.ofNat 16 position))

theorem TableValuesAgree.update {left right : Call} {before after : Memory} {level : Nat}
    (valid : level ≤ 6) (agrees : TableValuesAgree left right before after level)
    {index : Nat} (inside : index < tableCapacity level) (position : Nat) :
    TableValuesAgree left right (updateSlot left before index position) (updateSlot right after index position) level := by
  intro slot inRange
  unfold updateSlot
  by_cases same : slot = index
  · subst slot
    rw [table_store_same, table_store_same]
  · have cap := (tableCapacity_bounds valid).2
    rw [table_store_other left before _ (by omega) (by omega) same,
      table_store_other right after _ (by omega) (by omega) same]
    exact agrees slot inRange

theorem initialTablesAgree {left right : Call} {before after : Memory} {level : Nat}
    (first : ValidTable left before level 1) (second : ValidTable right after level 1) :
    TableValuesAgree left right before after level := by
  intro i inside
  apply BitVec.eq_of_toNat_eq
  have l := first i inside
  have r := second i inside
  omega

end Snappy.CompressBlock.RISCV64

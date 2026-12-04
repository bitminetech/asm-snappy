import SnappyProofs.CompressBlock.ARM64LiteralPayload
import SnappyProofs.CompressBlock.ARM64Permissions

namespace Snappy.CompressBlock.ARM64

open Arm64

private theorem addr_next (a : Addr) (i : Nat) :
    a + 1 + BitVec.ofNat 64 i = a + BitVec.ofNat 64 (i + 1) := by
  change a + BitVec.ofNat 64 1 + BitVec.ofNat 64 i = _
  rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat, Nat.add_comm 1 i]

theorem tail_memory_outside (m : Memory) (src dst a : Addr) (n : Nat)
    (outside : ∀ i < n, a ≠ dst + BitVec.ofNat 64 i) :
    (literalTailMemory m src dst n).cells a = m.cells a := by
  induction n generalizing m src dst with
  | zero => rfl
  | succ n ih =>
      have distinct : a ≠ dst := by
        simpa only [BitVec.ofNat_eq_ofNat, BitVec.add_zero] using outside 0 (by omega)
      rw [literalTailMemory, ih _ _ _ (fun i h => by rw [addr_next]; exact outside (i + 1) (by omega))]
      simp [Memory.write8, distinct]

/-- The pure result of the fetched byte-tail loop is the source byte at
every destination index, for separated input and output extents. -/
theorem tail_memory_exact (m : Memory) (src dst : Addr) (n : Nat)
    (fits : n ≤ 2 ^ 64)
    (separated : ∀ i < n, ∀ j < n, src + BitVec.ofNat 64 i ≠ dst + BitVec.ofNat 64 j) :
    ∀ i < n, (literalTailMemory m src dst n).read8 (dst + BitVec.ofNat 64 i) =
      m.read8 (src + BitVec.ofNat 64 i) := by
  induction n generalizing m src dst with
  | zero => omega
  | succ n ih =>
    intro i inRange
    cases i with
    | zero =>
      simp only [BitVec.ofNat_eq_ofNat, BitVec.add_zero, literalTailMemory]
      unfold Memory.read8
      rw [tail_memory_outside]
      · simp [Memory.write8]
      · intro i hi
        change dst ≠ (dst + 1 : Addr) + BitVec.ofNat 64 i
        rw [addr_next]
        intro alias
        have offsets : (0#64) = BitVec.ofNat 64 (i + 1) :=
          (BitVec.add_right_inj dst).mp ((BitVec.add_zero dst).trans alias)
        have hmod : (i + 1) % (2 ^ 64) = i + 1 := Nat.mod_eq_of_lt (by omega)
        have zero : 0 = i + 1 := by
          simpa only [BitVec.toNat_ofNat, hmod] using congrArg BitVec.toNat offsets
        omega
    | succ i =>
      rw [literalTailMemory, ← addr_next dst i, ← addr_next src i]
      have next := ih (m.write8 dst (m.read8 src)) (src + 1) (dst + 1) (by omega)
        (fun a af b bf => by rw [addr_next, addr_next]; exact separated (a + 1) (by omega) (b + 1) (by omega))
        i (by omega)
      rw [next, addr_next, read_byte_outside]
      have apart := separated (i + 1) inRange 0 (by omega)
      simpa only [BitVec.ofNat_eq_ofNat, BitVec.add_zero] using apart


theorem read64_extract (m : Memory) (a : Addr) (i : Nat) (bounded : i < 8) :
    (m.read64 a).extractLsb' (8 * i) 8 = m.read8 (a + BitVec.ofNat 64 i) := by
  have index : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
  rcases index with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp (disch := decide) only [Memory.read64, Nat.reduceMul, Nat.reduceSub,
      BitVec.extractLsb'_append_eq_right, BitVec.extractLsb'_append_eq_of_le,
      BitVec.extractLsb'_eq_self]

/-- Every byte in a copied word matches its original source bit slice. -/
theorem word_bytes_exact (m : Memory) (src dst : Addr) (i : Nat) (bounded : i < 8) :
    (m.write64 dst (m.read64 src)).read8 (dst + BitVec.ofNat 64 i) =
      m.read8 (src + BitVec.ofNat 64 i) := by
  rw [← read64_extract _ dst i bounded, SnappyProofs.ARM64Memory.write64_read64_same,
    read64_extract m src i bounded]


private theorem addr_eight (a : Addr) (i : Nat) :
    a + 8 + BitVec.ofNat 64 i = a + BitVec.ofNat 64 (8 + i) := by
  change a + BitVec.ofNat 64 8 + BitVec.ofNat 64 i = _
  rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat]

theorem words_memory_outside (m : Memory) (src dst a : Addr) (n : Nat)
    (outside : ∀ i < 8 * n, a ≠ dst + BitVec.ofNat 64 i) :
    (literalWordsMemory m src dst n).cells a = m.cells a := by
  induction n generalizing m src dst with
  | zero => rfl
  | succ n ih =>
    rw [literalWordsMemory, ih _ _ _ (fun i hi => by rw [addr_eight]; exact outside (8 + i) (by omega))]
    exact SnappyProofs.ARM64Memory.write64_cells_outside _ _ _ _ (fun i hi => outside i (by omega))

/-- Every byte copied by the word loop is the corresponding original
source byte, for disjoint source and destination memory. -/
theorem words_memory_exact (m : Memory) (src dst : Addr) (n : Nat)
    (fits : 8 * n ≤ 2 ^ 64)
    (separated : ∀ i < 8 * n, ∀ j < 8 * n, src + BitVec.ofNat 64 i ≠ dst + BitVec.ofNat 64 j) :
    ∀ i < 8 * n, (literalWordsMemory m src dst n).read8 (dst + BitVec.ofNat 64 i) =
      m.read8 (src + BitVec.ofNat 64 i) := by
  induction n generalizing m src dst with
  | zero => omega
  | succ n ih =>
    intro i inRange
    by_cases first : i < 8
    · rw [literalWordsMemory]
      have outside : ∀ j < 8 * n, dst + BitVec.ofNat 64 i ≠ dst + 8 + BitVec.ofNat 64 j := by
        intro j hj
        rw [addr_eight]
        intro same
        have eq := congrArg BitVec.toNat ((BitVec.add_right_inj dst).mp same)
        simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : 8 + j < 2 ^ 64)] at eq
        omega
      have frame := words_memory_outside (m.write64 dst (m.read64 src)) (src + 8) (dst + 8)
        (dst + BitVec.ofNat 64 i) n outside
      have read : (literalWordsMemory (m.write64 dst (m.read64 src)) (src + 8) (dst + 8) n).read8
          (dst + BitVec.ofNat 64 i) = (m.write64 dst (m.read64 src)).read8 (dst + BitVec.ofNat 64 i) := by
        unfold Memory.read8
        rw [frame]
      rw [read, word_bytes_exact m src dst i first]
    · let rest := i - 8
      have reindex : 8 + rest = i := by dsimp only [rest]; omega
      have next (a : Addr) : a + 8 + BitVec.ofNat 64 rest = a + BitVec.ofNat 64 i := by
        rw [addr_eight, reindex]
      have remaining := ih (m.write64 dst (m.read64 src)) (src + 8) (dst + 8) (by omega)
        (fun a af b bf => by rw [addr_eight, addr_eight]; exact separated (8 + a) (by omega) (8 + b) (by omega))
        rest (by dsimp only [rest]; omega)
      rw [literalWordsMemory, ← next dst, remaining, next src]
      unfold Memory.read8
      rw [SnappyProofs.ARM64Memory.write64_cells_outside]
      exact fun j hj => separated i inRange j (by omega)


/-- The entire literal payload copies the requested original input
bytes, including the switch from word to byte copying. -/
theorem literal_payload_exact (m : Memory) (src dst : Addr) (n : Nat)
    (fits : n ≤ 2 ^ 64)
    (separated : ∀ i < n, ∀ j < n, src + BitVec.ofNat 64 i ≠ dst + BitVec.ofNat 64 j) :
    ∀ i < n, (literalPayloadMemory m src dst n).read8 (dst + BitVec.ofNat 64 i) =
      m.read8 (src + BitVec.ofNat 64 i) := by
  intro i range
  let words := n / 8
  let tail := n % 8
  let mid := literalWordsMemory m src dst words
  let skipped := BitVec.ofNat 64 (8 * words)
  have len : n = 8 * words + tail := (Nat.div_add_mod n 8).symm
  have address (a : Addr) (k : Nat) :
      (a + skipped) + BitVec.ofNat 64 k = a + BitVec.ofNat 64 (8 * words + k) := by
    dsimp only [skipped]
    rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat]
  change (literalTailMemory mid (src + skipped) (dst + skipped) tail).read8
    (dst + BitVec.ofNat 64 i) = _
  by_cases first : i < 8 * words
  · have outside : ∀ j < tail, dst + BitVec.ofNat 64 i ≠ dst + skipped + BitVec.ofNat 64 j := by
      intro j hj
      rw [address]
      intro same
      have offsets := congrArg BitVec.toNat ((BitVec.add_right_inj dst).mp same)
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : 8 * words + j < 2 ^ 64)] at offsets
      omega
    have frame : (literalTailMemory mid (src + skipped) (dst + skipped) tail).read8
        (dst + BitVec.ofNat 64 i) = mid.read8 (dst + BitVec.ofNat 64 i) := by
      unfold Memory.read8
      rw [tail_memory_outside _ _ _ _ _ outside]
    rw [frame]
    exact words_memory_exact m src dst words (by omega)
      (fun x hx y hy => separated x (by omega) y (by omega)) i first
  · let j := i - 8 * words
    have equal : 8 * words + j = i := by dsimp only [j]; omega
    have atByte (a : Addr) : (a + skipped) + BitVec.ofNat 64 j = a + BitVec.ofNat 64 i := by
      rw [address, equal]
    have separateTail : ∀ x < tail, ∀ y < tail,
        src + skipped + BitVec.ofNat 64 x ≠ dst + skipped + BitVec.ofNat 64 y := by
      intro x hx y hy
      rw [address, address]
      exact separated (8 * words + x) (by omega) (8 * words + y) (by omega)
    have tailCopy := tail_memory_exact mid (src + skipped) (dst + skipped) tail (by omega)
      separateTail j (by dsimp only [j]; omega)
    rw [atByte, atByte] at tailCopy
    rw [tailCopy]
    unfold Memory.read8
    rw [words_memory_outside]
    exact fun k hk => separated i range k (by omega)


theorem literal_payload_outside (m : Memory) (src dst a : Addr) (n : Nat)
    (outside : ∀ i < n, a ≠ dst + BitVec.ofNat 64 i) :
    (literalPayloadMemory m src dst n).cells a = m.cells a := by
  let words := n / 8
  let tail := n % 8
  let mid := literalWordsMemory m src dst words
  let skipped := BitVec.ofNat 64 (8 * words)
  have len : n = 8 * words + tail := (Nat.div_add_mod n 8).symm
  have outTail : ∀ i < tail, a ≠ dst + skipped + BitVec.ofNat 64 i := by
    intro i hi
    dsimp only [skipped]
    rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat]
    exact outside (8 * words + i) (by omega)
  change (literalTailMemory mid (src + skipped) (dst + skipped) tail).cells a = _
  rw [tail_memory_outside _ _ _ _ _ outTail]
  exact words_memory_outside m src dst a words (fun i hi => outside i (by omega))

end Snappy.CompressBlock.ARM64

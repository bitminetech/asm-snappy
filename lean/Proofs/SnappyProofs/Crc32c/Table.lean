import EthLib.Cryptography.Hash.Crc.Crc32c

import SnappyProofs.Crc32cImage

namespace SnappyProofs.Crc32c

open EthLib.Cryptography.Hash

abbrev Word := BitVec 32

def reflectedShift (word : Word) (bit : Bool) : Word :=
  (word >>> 1) ^^^ (if word.getLsbD 0 ^^ bit then 0x82f63b78#32 else 0#32)

private theorem reverse_xor (x y : Word) :
    (x ^^^ y).reverse = x.reverse ^^^ y.reverse := by
  apply BitVec.eq_of_getLsbD_eq_iff.mpr
  intro i valid
  simp only [BitVec.getLsbD_reverse, BitVec.getMsbD_eq_getLsbD,
    BitVec.getLsbD_xor, decide_eq_true valid, Bool.true_and]

private theorem reverse_left_shift (x : Word) :
    (x <<< 1).reverse = x.reverse >>> 1 := by
  apply BitVec.eq_of_getLsbD_eq_iff.mpr
  intro i valid
  rw [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_reverse, BitVec.getLsbD_reverse]
  simp only [BitVec.getMsbD_eq_getLsbD, BitVec.getLsbD_shiftLeft, decide_eq_true valid,
    Bool.true_and]
  have index : 32 - 1 - i - 1 = 32 - 1 - (1 + i) := by omega
  have inside : 32 - 1 - i < 32 := by omega
  rw [index, decide_eq_true inside]
  by_cases last : 1 + i < 32
  · have nonzero : ¬32 - 1 - i < 1 := by omega
    simp only [last, nonzero, decide_true, decide_false, Bool.not_false, Bool.true_and]
  · have zero : 32 - 1 - i < 1 := by omega
    simp only [last, zero, decide_true, decide_false, Bool.not_true, Bool.false_and, Bool.true_and]

private theorem upper_bit (x : UInt32) :
    (x >>> 31 == 1) = x.toBitVec.getLsbD 31 := by
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq, UInt32.eq_iff_toBitVec_eq]
  change x.toBitVec >>> 31 = 1#32 ↔ x.toBitVec.getLsbD 31 = true
  constructor
  · intro same
    have low := congrArg (fun word : Word => word.getLsbD 0) same
    simpa [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_one] using low
  · intro bit
    apply BitVec.eq_of_getLsbD_eq_iff.mpr
    intro i within
    rw [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_one]
    by_cases first : i = 0
    · subst i
      simpa using bit
    · have outside : 32 ≤ 31 + i := by omega
      rw [BitVec.getLsbD_of_ge _ _ outside]
      simp [first]

/-- Reflection conjugates the exact EthLib polynomial bit step to the
right-shifting Castagnoli recurrence used by the linked table. -/
theorem reflect_ethlib_step (x : UInt32) (bit : Bool) :
    (Crc.shift Crc32c.generator x bit).toBitVec.reverse =
      reflectedShift x.toBitVec.reverse bit := by
  have generator : Crc32c.generator.toBitVec.reverse = 0x82f63b78#32 := by decide +kernel
  have low : x.toBitVec.reverse.getLsbD 0 = x.toBitVec.getLsbD 31 := by
    rw [BitVec.getLsbD_reverse, BitVec.getMsbD_eq_getLsbD]
    rfl
  unfold Crc.shift reflectedShift
  rw [upper_bit, low]
  split
  · change ((x.toBitVec <<< 1) ^^^ Crc32c.generator.toBitVec).reverse =
      (x.toBitVec.reverse >>> 1) ^^^ 0x82f63b78#32
    rw [reverse_xor, reverse_left_shift, generator]
  · change (x.toBitVec <<< 1).reverse = (x.toBitVec.reverse >>> 1) ^^^ 0#32
    rw [reverse_left_shift]
    simp

theorem reflect_ethlib_bits (x : UInt32) (bits : List Bool) :
    (bits.foldl (Crc.shift Crc32c.generator) x).toBitVec.reverse =
      bits.foldl reflectedShift x.toBitVec.reverse := by
  induction bits generalizing x with
  | nil => rfl
  | cons bit bits ih =>
    simp only [List.foldl_cons, ih, reflect_ethlib_step]

def byteBits (byte : UInt8) : List Bool :=
  (List.range 8).map (fun i => ((byte >>> i.toUInt8) &&& 1 == 1))

theorem reflect_ethlib_byte (x : UInt32) (byte : UInt8) :
    (Crc.shiftByte Crc32c.generator x byte).toBitVec.reverse =
      (byteBits byte).foldl reflectedShift x.toBitVec.reverse := by
  rw [← reflect_ethlib_bits]
  simp only [Crc.shiftByte, byteBits, List.foldl_map]

theorem reflect_ethlib_remainder (input : ByteArray) :
    (Crc.remainder Crc32c.generator input).toBitVec.reverse =
      input.data.toList.foldl (fun acc byte => (byteBits byte).foldl reflectedShift acc)
        0xffffffff#32 := by
  suffices go : ∀ (bytes : List UInt8) (acc : UInt32),
      (bytes.foldl (Crc.shiftByte Crc32c.generator) acc).toBitVec.reverse =
      bytes.foldl (fun acc byte => (byteBits byte).foldl reflectedShift acc)
        acc.toBitVec.reverse by
    have seed : (0xffffffff : UInt32).toBitVec.reverse = 0xffffffff#32 := by decide +kernel
    simpa only [Crc.remainder, seed] using go input.data.toList 0xffffffff
  intro bytes
  induction bytes with
  | nil => intro acc; rfl
  | cons byte bytes ih =>
    intro acc
    simp only [List.foldl_cons, ih, reflect_ethlib_byte]

def bitStep (word : Word) : Word := reflectedShift word false

def bitSteps : Nat → Word → Word
  | 0, word => word
  | n + 1, word => bitSteps n (bitStep word)

private theorem bitStep_xor_payload (word payload : Word) :
    bitStep (word ^^^ payload) =
      reflectedShift word (payload.getLsbD 0) ^^^ (payload >>> 1) := by
  unfold bitStep reflectedShift
  rw [BitVec.getLsbD_xor, BitVec.ushiftRight_xor_distrib]
  simp only [Bool.xor_false]
  split <;> ac_rfl

private theorem bitStep_xor (left right : Word) :
    bitStep (left ^^^ right) = bitStep left ^^^ bitStep right := by
  unfold bitStep reflectedShift
  simp only [BitVec.ushiftRight_xor_distrib, BitVec.getLsbD_xor, Bool.xor_false]
  apply BitVec.eq_of_getLsbD_eq_iff.mpr
  intro i _
  cases left.getLsbD 0 <;> cases right.getLsbD 0 <;>
    simp only [Bool.xor_false, Bool.xor_true, Bool.not_false, Bool.not_true,
      Bool.false_eq_true, ↓reduceIte, BitVec.getLsbD_xor, BitVec.getLsbD_zero] <;>
    cases (left >>> 1).getLsbD i <;> cases (right >>> 1).getLsbD i <;>
    cases (0x82f63b78#32).getLsbD i <;> rfl

theorem bitSteps_xor (n : Nat) (left right : Word) :
    bitSteps n (left ^^^ right) = bitSteps n left ^^^ bitSteps n right := by
  induction n generalizing left right with
  | zero => rfl
  | succ n ih =>
    simp only [bitSteps, bitStep_xor, ih]

def feedBits : Nat → Word → Word → Word
  | 0, word, _ => word
  | n + 1, word, payload =>
      feedBits n (reflectedShift word (payload.getLsbD 0)) (payload >>> 1)

theorem bitSteps_feed (n : Nat) (word payload : Word) :
    bitSteps n (word ^^^ payload) = feedBits n word payload ^^^ (payload >>> n) := by
  induction n generalizing word payload with
  | zero => simp [bitSteps, feedBits]
  | succ n ih =>
    simp only [bitSteps, feedBits, bitStep_xor_payload, ih]
    congr 1
    apply BitVec.eq_of_getLsbD_eq_iff.mpr
    intro i _
    simp only [BitVec.getLsbD_ushiftRight]
    congr 1
    omega

private theorem shiftRight_add (word : Word) (left right : Nat) :
    (word >>> left) >>> right = word >>> (left + right) := by
  apply BitVec.eq_of_getLsbD_eq_iff.mpr
  intro i _
  simp only [BitVec.getLsbD_ushiftRight]
  congr 1
  omega

private theorem bitSteps_low_zero (n : Nat) (word : Word)
    (zero : ∀ i, i < n → word.getLsbD i = false) :
    bitSteps n word = word >>> n := by
  induction n generalizing word with
  | zero => simp [bitSteps]
  | succ n ih =>
    have first := zero 0 (by omega)
    have remaining : ∀ i, i < n → (word >>> 1).getLsbD i = false := by
      intro i within
      rw [BitVec.getLsbD_ushiftRight]
      exact zero (1 + i) (by omega)
    simp only [bitSteps, bitStep, reflectedShift, Bool.xor_false, first, Bool.false_eq_true,
      ↓reduceIte, BitVec.xor_zero]
    rw [ih _ remaining, shiftRight_add, Nat.add_comm 1 n]

private theorem bitStep_spec (word : UInt32) :
    (reflectedBit word).toBitVec = bitStep word.toBitVec := by
  have low : (word &&& 1 == 1) = word.toBitVec.getLsbD 0 := by
    apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq, UInt32.eq_iff_toBitVec_eq]
    change word.toBitVec &&& 1#32 = 1#32 ↔ _
    constructor
    · intro masked
      have observation := congrArg (fun word : Word => word.getLsbD 0) masked
      rw [BitVec.getLsbD_and, BitVec.getLsbD_one] at observation
      change (word.toBitVec.getLsbD 0 && true) = true at observation
      simpa only [Bool.and_true] using observation
    · intro first
      apply BitVec.eq_of_getLsbD_eq_iff.mpr
      intro i _
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_one, show decide (0 < 32) = true by decide, Bool.true_and]
      by_cases index : i = 0
      · subst i
        simp [first]
      · simp [index]
  simp only [reflectedBit, bitStep, reflectedShift, Bool.xor_false, low]
  split <;> rfl

private theorem bitSteps_spec (n : Nat) (word : UInt32) :
    ((List.replicate n ()).foldl (fun acc _ => reflectedBit acc) word).toBitVec =
      bitSteps n word.toBitVec := by
  induction n generalizing word with
  | zero => rfl
  | succ n ih =>
    simp only [List.replicate_succ, List.foldl_cons, bitSteps, ih, bitStep_spec]

private theorem split_word (word : Word) :
    word = (word >>> 8 <<< 8) ^^^ ((word.setWidth 8).setWidth 32) := by
  apply BitVec.eq_of_getLsbD_eq_iff.mpr
  intro i within
  simp only [BitVec.getLsbD_xor, BitVec.getLsbD_shiftLeft,
    BitVec.getLsbD_ushiftRight, BitVec.getLsbD_setWidth, decide_eq_true within, Bool.true_and]
  by_cases low : i < 8
  · simp [low]
  · rw [show 8 + (i - 8) = i by omega]
    simp [low]

private theorem high_steps (word : Word) :
    bitSteps 8 (word >>> 8 <<< 8) = word >>> 8 := by
  rw [bitSteps_low_zero]
  · apply BitVec.eq_of_getLsbD_eq_iff.mpr
    intro i _
    simp [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft]
    exact BitVec.lt_of_getLsbD
  · intro i low
    simp [BitVec.getLsbD_shiftLeft, low]

theorem exact_table_step (word : Word) (byte : UInt8) :
    feedBits 8 word (byte.toBitVec.setWidth 32) =
      (word >>> 8) ^^^ (tableEntry (UInt8.ofBitVec
        ((word ^^^ byte.toBitVec.setWidth 32).setWidth 8))).toBitVec := by
  let mixed := word ^^^ byte.toBitVec.setWidth 32
  have payloadGone : (byte.toBitVec.setWidth 32) >>> 8 = 0#32 := by
    apply BitVec.eq_of_getLsbD_eq_iff.mpr
    intro i _
    simp [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_setWidth]
  have highMixed : mixed >>> 8 = word >>> 8 := by
    simp only [mixed, BitVec.ushiftRight_xor_distrib, payloadGone, BitVec.xor_zero]
  have table : (tableEntry (UInt8.ofBitVec (mixed.setWidth 8))).toBitVec =
      bitSteps 8 (mixed.setWidth 8 |>.setWidth 32) :=
    bitSteps_spec 8 (UInt8.ofBitVec (mixed.setWidth 8)).toUInt32
  have folded : bitSteps 8 mixed = feedBits 8 word (byte.toBitVec.setWidth 32) := by
    simpa only [mixed, payloadGone, BitVec.xor_zero] using
      bitSteps_feed 8 word (byte.toBitVec.setWidth 32)
  rw [← folded, table, ← highMixed]
  calc
    bitSteps 8 mixed = bitSteps 8 ((mixed >>> 8 <<< 8) ^^^ (mixed.setWidth 8).setWidth 32) :=
      congrArg (bitSteps 8) (split_word mixed)
    _ = _ := by rw [bitSteps_xor, high_steps]

private theorem byteBits_eq (byte : UInt8) :
    byteBits byte =
      (List.range 8).map (fun i => (byte.toBitVec.setWidth 32).getLsbD i) := by
  have finite : ∀ i : Fin 256,
      byteBits (UInt8.ofNat i.val) =
        (List.range 8).map (fun j => ((UInt8.ofNat i.val).toBitVec.setWidth 32).getLsbD j) := by
    decide +kernel
  simpa only [Fin.val_mk, UInt8.ofNat_toNat] using finite ⟨byte.toNat, byte.toBitVec.isLt⟩

private theorem feedBits_eight (word payload : Word) :
    feedBits 8 word payload =
      ((List.range 8).map payload.getLsbD).foldl reflectedShift word := by
  change feedBits 8 word payload =
    [payload.getLsbD 0, payload.getLsbD 1, payload.getLsbD 2, payload.getLsbD 3,
     payload.getLsbD 4, payload.getLsbD 5, payload.getLsbD 6,
     payload.getLsbD 7].foldl reflectedShift word
  simp only [feedBits, List.foldl_cons, List.foldl_nil, BitVec.getLsbD_ushiftRight]

def linkedTableStep (word : Word) (byte : UInt8) : Word :=
  let index := (word ^^^ byte.toBitVec.setWidth 32).setWidth 8
  (word >>> 8) ^^^ (SnappyModels.Crc32c.tableWords[index.toNat]!).toBitVec

theorem linkedTableStep_eq (word : Word) (byte : UInt8) :
    linkedTableStep word byte = (byteBits byte).foldl reflectedShift word := by
  unfold linkedTableStep
  rw [byteBits_eq, ← feedBits_eight, exact_table_step]
  let index := (word ^^^ byte.toBitVec.setWidth 32).setWidth 8
  have table := table_image_correct ⟨index.toNat, index.isLt⟩
  have indexEq : UInt8.ofNat index.toNat = UInt8.ofBitVec index :=
    UInt8.ofNat_toNat (x := UInt8.ofBitVec index)
  simp only [indexEq] at table
  exact congrArg (fun entry : UInt32 => (word >>> 8) ^^^ entry.toBitVec) table

theorem linked_table_remainder (input : ByteArray) :
    input.data.toList.foldl linkedTableStep 0xffffffff#32 =
      (Crc.remainder Crc32c.generator input).toBitVec.reverse := by
  rw [reflect_ethlib_remainder]
  congr 1
  funext word byte
  exact linkedTableStep_eq word byte

end SnappyProofs.Crc32c

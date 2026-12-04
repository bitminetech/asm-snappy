import SnappyProofs.UncompressBlock.X86_64Entry

namespace Snappy.UncompressBlock.X86_64

open X86

theorem read_writeN_outside (m : Mem) (destination address : Val) (value : Val) (count : Nat)
    (outside : ¬ Region destination count address) :
    (m.writeN destination value count).read address = m.read address := by
  induction count generalizing m destination value with
  | zero => rfl
  | succ count ih =>
    rw [Mem.writeN]
    have different : address ≠ destination := by
      intro equal
      exact outside ⟨0, by omega, by simpa using equal⟩
    have outsideTail : ¬ Region (destination + 1) count address := by
      rintro ⟨index, inside, equal⟩
      apply outside
      refine ⟨index + 1, by omega, ?_⟩
      rw [equal, BitVec.ofNat_add]
      ac_rfl
    rw [ih _ _ _ outsideTail, Mem.read_write_ne _ _ _ _ different]

theorem readSize_eq_of_outside {initial current : Cpu} (unchanged : CellsUnchangedOutsideOutput initial current)
    (address : Val) (size : Size) (outside : ∀ index < size.bytes,
      ¬ OutputByte initial (address + BitVec.ofNat 64 index)) :
    current.mem.readSize size address = initial.mem.readSize size address := by
  apply Mem.readN_congr
  exact fun index inside => unchanged.read_eq _ (outside index inside)

theorem image_kept {initial current : Cpu} (image : ImageLoaded initial.rip initial.mem)
    (unchanged : CellsUnchangedOutsideOutput initial current)
    (disjoint : ∀ address, OutputByte initial address → ¬ CodeByte initial address) :
    ImageLoaded initial.rip current.mem := by
  intro site member
  rw [← image site member]
  unfold Site.bytesAt
  simp only [List.length_map, List.length_range]
  apply List.map_congr_left
  intro index listed
  have inside := List.mem_range.mp listed
  have bound := site_within member
  congr 1
  apply unchanged.read_eq
  intro written
  apply disjoint _ written
  exact ⟨site.offset + index, by omega, by rw [BitVec.ofNat_add, BitVec.add_assoc]⟩

theorem span_distance (base : Val) {before after : Nat}
    (ordered : before ≤ after) (noWrap : after < 2 ^ 64) :
    ((base + BitVec.ofNat 64 after) - (base + BitVec.ofNat 64 before)).toNat = after - before := by
  have fits : before < 2 ^ 64 := by omega
  have cancel : (base + BitVec.ofNat 64 after) - (base + BitVec.ofNat 64 before) =
      BitVec.ofNat 64 after - BitVec.ofNat 64 before := by bv_omega
  rw [cancel, BitVec.ofNat_sub_ofNat_of_le _ _ fits ordered,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

theorem read_writeN_inside (m : Mem) (destination : Val) (value : Val) (count index : Nat)
    (inside : index < count) (small : count ≤ 8) :
    (m.writeN destination value count).read (destination + BitVec.ofNat 64 index) =
      (value >>> (8 * index)).setWidth 8 := by
  induction count generalizing m destination value index with
  | zero => omega
  | succ count ih =>
    rw [Mem.writeN]
    cases index with
    | zero =>
      have outside : ¬ Region (destination + 1) count destination := by
        rintro ⟨tail, valid, equal⟩
        have wrapped : (0#64 : Val) = BitVec.ofNat 64 (1 + tail) := by
          calc
            0#64 = destination - destination := (BitVec.sub_self _).symm
            _ = destination + 1 + BitVec.ofNat 64 tail - destination := by rw [← equal]
            _ = BitVec.ofNat 64 (1 + tail) := by
              rw [BitVec.ofNat_add, BitVec.add_assoc, BitVec.add_comm destination, BitVec.add_sub_cancel]
              rfl
        have impossible := congrArg BitVec.toNat wrapped
        simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 1 + tail < 2 ^ 64)] at impossible
        omega
      simp only [BitVec.add_zero, Nat.mul_zero, BitVec.ushiftRight_zero]
      rw [read_writeN_outside _ _ _ _ _ outside, Mem.read_write_same]
    | succ index =>
      have shift : destination + BitVec.ofNat 64 (index + 1) =
          destination + 1 + BitVec.ofNat 64 index := by
        rw [BitVec.ofNat_add]
        ac_rfl
      rw [shift, ih _ _ _ _ (by omega) (by omega), ← BitVec.shiftRight_add]
      congr 2
      omega


theorem readN_inside (m : Mem) (source : Val) (count index : Nat)
    (inside : index < count) (small : count ≤ 8) :
    ((m.readN source count >>> (8 * index)).setWidth 8) = m.read (source + BitVec.ofNat 64 index) := by
  induction count generalizing source index with
  | zero => omega
  | succ count ih =>
    rw [Mem.readN]
    cases index with
    | zero =>
      simp only [Nat.mul_zero, BitVec.ushiftRight_zero, BitVec.add_zero]
      apply BitVec.eq_of_getLsbD_eq_iff.mpr
      intro bit inByte
      simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, inByte,
        decide_true, Bool.true_and, Bool.not_true, Bool.and_false, Bool.false_and, Bool.false_or,
        show bit < 64 by omega]
    | succ index =>
      have address : source + BitVec.ofNat 64 (index + 1) =
          source + 1 + BitVec.ofNat 64 index := by
        rw [BitVec.ofNat_add]
        ac_rfl
      rw [address, ← ih _ _ (by omega) (by omega)]
      apply BitVec.eq_of_getLsbD_eq_iff.mpr
      intro bit inByte
      have room : 8 * (index + 1) + bit < 64 := by omega
      have shift : ¬8 * (index + 1) + bit < 8 := by omega
      have low : (m.read source).getLsbD (8 * (index + 1) + bit) = false :=
        BitVec.getLsbD_of_ge _ _ (by omega)
      have high : 8 * (index + 1) + bit - 8 = 8 * index + bit := by omega
      simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_or,
        inByte, room, shift, low, high, decide_true, decide_false, Bool.true_and, Bool.or_false, Bool.not_false]

/-- One x86 little-endian move writes each selected byte and preserves all
addresses outside its destination, even when source and destination overlap. -/
theorem read_copyN {m : Mem} {source destination : Val} {count index : Nat}
    (inside : index < count) (small : count ≤ 8) :
    (m.writeN destination (m.readN source count) count).read (destination + BitVec.ofNat 64 index) =
      m.read (source + BitVec.ofNat 64 index) := by
  rw [read_writeN_inside _ _ _ _ _ inside small]
  exact readN_inside _ _ _ _ inside small


theorem writeN_records (m : Mem) (base value : Val) (count : Nat) :
    ∃ written : List (Val × BitVec 8), (m.writeN base value count).bytes = written ++ m.bytes ∧
      ∀ byte ∈ written, Region base count byte.1 := by
  induction count generalizing m base value with
  | zero => exact ⟨[], rfl, by simp⟩
  | succ count ih =>
    obtain ⟨tail, final, touched⟩ := ih (m.write base (value.setWidth 8)) (base + 1) (value >>> 8)
    refine ⟨tail ++ [(base, value.setWidth 8)], ?_, ?_⟩
    · rw [Mem.writeN, final, List.append_assoc]
      rfl
    · intro pair included
      rcases List.mem_append.mp included with earlier | last
      · obtain ⟨index, inside, equal⟩ := touched pair earlier
        refine ⟨index + 1, by omega, ?_⟩
        rw [equal, BitVec.ofNat_add]
        ac_rfl
      · simp only [List.mem_singleton] at last
        subst pair
        exact ⟨0, by omega, by simp⟩

theorem writeN_written (memory : Mem) (address value : Val) (width : Nat) :
    ∃ updates : List (Val × BitVec 8), (memory.writeN address value width).bytes = updates ++ memory.bytes ∧
      ∀ position, Region address width position ↔ position ∈ updates.map Prod.fst := by
  induction width generalizing memory address value with
  | zero =>
    refine ⟨[], rfl, ?_⟩
    intro position
    simp [Region]
  | succ width ih =>
    obtain ⟨tail, stepped, contains⟩ := ih (memory.write address (value.setWidth 8)) (address + 1) (value >>> 8)
    refine ⟨tail ++ [(address, value.setWidth 8)], ?_, ?_⟩
    · rw [Mem.writeN, stepped, List.append_assoc]
      rfl
    · intro position
      rw [List.map_append, List.mem_append, ← contains]
      change Region address (width + 1) position ↔ Region (address + 1) width position ∨ position ∈ [address]
      rw [List.mem_singleton]
      constructor
      · rintro ⟨index, valid, eq⟩
        cases index with
        | zero => right; simpa using eq
        | succ index =>
          left
          refine ⟨index, by omega, ?_⟩
          rw [eq, BitVec.ofNat_add]
          ac_rfl
      · rintro (⟨index, valid, eq⟩ | equal)
        · refine ⟨index + 1, by omega, ?_⟩
          rw [eq, BitVec.ofNat_add]
          ac_rfl
        · exact ⟨0, by omega, by simpa using equal⟩

theorem writeN_extends_initialized {initial current final : Cpu} {count width : Nat} {value : Val}
    (outside : CellsUnchangedOutsideOutput initial current)
    (previous : InitializedOutput initial current count)
    (written : final.mem = current.mem.writeN (outputBase initial + BitVec.ofNat 64 count) value width) :
    InitializedOutput initial final (count + width) := by
  obtain ⟨original, originalBytes, _⟩ := outside
  obtain ⟨new, newBytes, occurred⟩ :=
    writeN_written current.mem (outputBase initial + BitVec.ofNat 64 count) value width
  have finalBytes : final.mem.bytes = (new ++ original) ++ initial.mem.bytes := by
    rw [written, newBytes, originalBytes, List.append_assoc]
  intro index inside
  rw [writesSince_eq finalBytes, List.map_append, List.mem_append]
  by_cases prior : index < count
  · exact .inr (writesSince_eq originalBytes ▸ previous index prior)
  · apply Or.inl
    apply (occurred _).mp
    refine ⟨index - count, by omega, ?_⟩
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    congr 2
    omega

theorem preserves_output_limit {initial current : Cpu} {destination value : Val} {count : Nat}
    (unchanged : CellsUnchangedOutsideOutput initial current)
    (writable : ∀ address, Region destination count address → OutputByte initial address) :
    CellsUnchangedOutsideOutput initial { current with mem := current.mem.writeN destination value count } := by
  obtain ⟨written, before, existing⟩ := unchanged
  obtain ⟨appended, after, accesses⟩ := writeN_records current.mem destination value count
  refine ⟨appended ++ written, ?_, ?_⟩
  · change (current.mem.writeN destination value count).bytes = _
    rw [after, before, List.append_assoc]
  · intro update listed
    rcases List.mem_append.mp listed with new | old
    · exact writable _ (accesses update new)
    · exact existing update old


end Snappy.UncompressBlock.X86_64

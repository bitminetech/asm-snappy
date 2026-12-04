import SnappyProofs.UncompressBlock.X86_64PublicLiveReplay

namespace Snappy.UncompressBlock.X86_64

open X86

private theorem readLane {left right : Mem} {base : Val} (equal : left.readSize .q base = right.readSize .q base)
    {i : Nat} (inside : i < 8) :
    left.read (base + BitVec.ofNat 64 i) = right.read (base + BitVec.ofNat 64 i) := by
  have a := readN_inside left base 8 i inside (by decide)
  have b := readN_inside right base 8 i inside (by decide)
  change left.readN base 8 = right.readN base 8 at equal
  rw [equal] at a
  exact a.symm.trans b

private theorem equalDescriptor {left right : Mem} {base : Val}
    (cursor : left.readSize .q base = right.readSize .q base)
    (length : left.readSize .q (base + 8#64) = right.readSize .q (base + 8#64))
    {i : Nat} (inside : i < 16) :
    left.read (base + BitVec.ofNat 64 i) = right.read (base + BitVec.ofNat 64 i) := by
  by_cases first : i < 8
  · exact readLane cursor first
  · have atTail : i - 8 < 8 := by omega
    have address : base + BitVec.ofNat 64 i = base + 8#64 + BitVec.ofNat 64 (i - 8) := by
      have split : i = 8 + (i - 8) := by omega
      conv => lhs; rw [split, BitVec.ofNat_add, ← BitVec.add_assoc]
    rw [address]
    exact readLane length atTail

theorem liveCallEqOfLayout {left right : CallState}
    (code : left.cpu.rip = right.cpu.rip)
    (source : sourceHeader left.cpu = sourceHeader right.cpu)
    (dest : outputHeader left.cpu = outputHeader right.cpu)
    (stack : left.cpu.regs.rsp = right.cpu.regs.rsp)
    (sourcePointer : sourceBase left.cpu = sourceBase right.cpu)
    (sourceExtent : sourceSize left.cpu = sourceSize right.cpu)
    (destPointer : outputBase left.cpu = outputBase right.cpu)
    (destExtent : outputSize left.cpu = outputSize right.cpu)
    (stream : sourceBytes left.cpu = sourceBytes right.cpu)
    (ret : callerLink left.cpu = callerLink right.cpu) :
    LiveCallEq left right := by
  refine ⟨code, source, dest, stack, ?_⟩
  intro address publicByte
  rcases publicByte with sourceDesc | destDesc | bytes | link
  · obtain ⟨i, inside, rfl⟩ := sourceDesc
    apply equalDescriptor ?_ ?_ inside
    · unfold sourceBase at sourcePointer
      rwa [← source] at sourcePointer
    · unfold sourceSize at sourceExtent
      rw [← source] at sourceExtent
      exact BitVec.eq_of_toNat_eq sourceExtent
  · obtain ⟨i, inside, rfl⟩ := destDesc
    apply equalDescriptor ?_ ?_ inside
    · unfold outputBase at destPointer
      rwa [← dest] at destPointer
    · unfold outputSize at destExtent
      rw [← dest] at destExtent
      exact BitVec.eq_of_toNat_eq destExtent
  · obtain ⟨i, inside, rfl⟩ := bytes
    have a : i < (sourceBytes left.cpu).length := by rwa [source_length]
    have b : i < (sourceBytes right.cpu).length := by rwa [source_length, ← sourceExtent]
    have same := congrArg (fun source : List UInt8 => source[i]?) stream
    rw [List.getElem?_eq_getElem a, List.getElem?_eq_getElem b] at same
    have values := congrArg UInt8.toBitVec (Option.some.inj same)
    simpa only [sourceBytes, List.getElem_map, List.getElem_range, UInt8.toBitVec_ofBitVec,
      ← sourcePointer] using values
  · obtain ⟨i, inside, rfl⟩ := link
    unfold callerLink at ret
    rw [← stack] at ret
    exact readLane ret inside

end Snappy.UncompressBlock.X86_64

import SnappyProofs.CompressBlock.X86_64LiteralHeader
import SnappyProofs.CompressBlock.X86_64LiteralSetup

namespace Snappy.CompressBlock.X86_64

open X86 EthLib.Networking.Snappy

def literalCount (s : Cpu) : Nat := s.regs.r14.toNat - s.regs.r13.toNat

def literalSource (s : Cpu) : Val := s.regs.r8 + s.regs.r13

def literalOutput (s : Cpu) : List UInt8 :=
  literalHeader (literalCount s) ++ spanBytes s.mem (literalSource s) (literalCount s)

private theorem offset_add (base : Val) (a b : Nat) :
    base + BitVec.ofNat 64 a + BitVec.ofNat 64 b = base + BitVec.ofNat 64 (a + b) := by
  rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat]

private theorem payloadSaved_header {r t : Regs} (frame : literalHeaderSaved t = literalHeaderSaved r) :
    payloadSaved t = payloadSaved r := by
  let trim := fun regs : Regs => (regs.set .rax 0).set .r11 0
  exact congrArg trim frame

private theorem header_rax {r t : Regs} (frame : literalHeaderSaved t = literalHeaderSaved r) :
    t.rax = r.rax := by
  change (literalHeaderSaved t).rax = (literalHeaderSaved r).rax
  exact congrArg Regs.rax frame

private theorem header_r8 {r t : Regs} (frame : literalHeaderSaved t = literalHeaderSaved r) :
    t.r8 = r.r8 := by
  change (literalHeaderSaved t).r8 = (literalHeaderSaved r).r8
  exact congrArg Regs.r8 frame

private theorem header_r13 {r t : Regs} (frame : literalHeaderSaved t = literalHeaderSaved r) :
    t.r13 = r.r13 := by
  change (literalHeaderSaved t).r13 = (literalHeaderSaved r).r13
  exact congrArg Regs.r13 frame

theorem literal_header_max {length : Nat} (pos : 0 < length) (fit : length ≤ 65536) :
    (literalHeader length).length ≤ 3 := by
  have form := literal_header_three_forms (length - 1) (by omega)
  rw [show length - 1 + 1 = length by omega] at form
  rw [form]
  split
  · simp
  · split <;> simp

/-- Each of the three complete literal macro expansions writes the
pinned EthLib header and original payload, advances its output cursor,
and preserves the unaffected registers and all bytes outside the write. -/
theorem emit_literal {s : Cpu} {base : Val} {offset : Nat}
    (known : literalStartKnown offset) (image : ImageLoaded base s.mem)
    (pc : s.rip = base + BitVec.ofNat 64 offset) (live : s.ms = none)
    (canon : ∀ i < 864, canonical (base + BitVec.ofNat 64 i) = true)
    (nonempty : s.regs.r13.toNat < s.regs.r14.toNat) (fit : literalCount s ≤ 65536)
    (sourceSeparate : ∀ i < literalCount s, ∀ j < literalCount s + 3,
      literalSource s + BitVec.ofNat 64 i ≠ s.regs.r10 + BitVec.ofNat 64 j)
    (codeSeparate : ∀ j < literalCount s + 3, ∀ i < 864,
      base + BitVec.ofNat 64 i ≠ s.regs.r10 + BitVec.ofNat 64 j) :
    ∃ t n trace, Prefix base s t n trace ∧ n ≤ 8 * literalCount s + 17 ∧
      t.rip = base + BitVec.ofNat 64 (offset + 121) ∧ t.ms = none ∧ ImageLoaded base t.mem ∧
      payloadSaved t.regs = payloadSaved s.regs ∧
      t.regs.r10 = s.regs.r10 + BitVec.ofNat 64 (literalOutput s).length ∧
      WriteSpan s.mem t.mem s.regs.r10 (literalOutput s) ∧
      DataTrace (ContainsByte (literalSource s) (literalCount s))
        (ContainsByte s.regs.r10 (literalOutput s).length) trace ∧
      WrittenSpan trace s.regs.r10 (literalOutput s).length := by
  let count := literalCount s
  let header := literalHeader count
  let start := literalSource s
  have positive : 0 < count := by unfold count literalCount; omega
  have headerMax : header.length ≤ 3 := literal_header_max positive fit
  have linkedGuard : literalGuardKnown (offset + 9) := by
    unfold literalGuardKnown
    rcases known with rfl | rfl | rfl <;> decide
  have linkedLoad : literalLoadOffset (offset + 65) := by
    unfold literalLoadOffset
    rcases known with rfl | rfl | rfl <;> decide
  have linkedWords : offset + 72 ∈ [262, 654, 791] := by rcases known with rfl | rfl | rfl <;> decide
  have linkedBytes : offset + 72 + 26 ∈ [288, 680, 817] := by rcases known with rfl | rfl | rfl <;> decide
  have inImage : offset + 121 < 864 := by rcases known with rfl | rfl | rfl <;> decide
  obtain ⟨a, first, measured, aPC, aLive, aMem, aRegs, measuredTrace⟩ := literal_measure known image pc live
  have aImage : ImageLoaded base a.mem := by rwa [aMem]
  have aCount : a.regs.rax.toNat = count - 1 := by
    rw [aRegs]
    change (s.regs.r14 - s.regs.r13 - 1#64).toNat = _
    have inner : (s.regs.r14 - s.regs.r13).toNat = count :=
      BitVec.toNat_sub_of_le (Nat.le_of_lt nonempty)
    rw [BitVec.toNat_sub_of_le, inner]
    · rfl
    · rw [BitVec.le_def, inner]
      change 1 ≤ count
      omega
  have aLimit : a.regs.rax.toNat < 65536 := by rw [aCount]; omega
  have aHeader : literalHeader (a.regs.rax.toNat + 1) = header := by
    rw [aCount, show count - 1 + 1 = count by omega]
  have aNoCode : ∀ i < 864, ¬ContainsByte a.regs.r10 3 (base + BitVec.ofNat 64 i) := by
    rw [aRegs]
    intro i hi
    rintro ⟨j, hj, equal⟩
    exact codeSeparate j (by omega) i hi equal
  obtain ⟨b, second, tagged, bPC, bLive, bRegs, bCursor, bSpan, taggedTrace, headerCoverage⟩ :=
    emit_literal_header linkedGuard aImage aPC aLive canon aLimit aNoCode
  rw [aHeader] at bCursor bSpan taggedTrace headerCoverage
  have headWrite : WriteSpan s.mem b.mem s.regs.r10 header := by rwa [aMem, aRegs] at bSpan
  have bDst : b.regs.r10 = s.regs.r10 + BitVec.ofNat 64 header.length := by rw [bCursor, aRegs]; rfl
  have stillCode (i : Nat) (hi : i < 864) : ¬ContainsByte s.regs.r10 header.length (base + BitVec.ofNat 64 i) := by
    rintro ⟨j, hj, same⟩
    exact codeSeparate j (by omega) i hi same
  have bImage : ImageLoaded base b.mem := image_after_span image headWrite stillCode
  have bAt : b.rip = base + BitVec.ofNat 64 (offset + 65) := bPC
  obtain ⟨c, third, prepared, cPC, cLive, cMem, cRegs, preparedTrace⟩ :=
    literal_payload_setup linkedLoad bImage bAt bLive
  have cImage : ImageLoaded base c.mem := by rwa [cMem]
  have cDst : c.regs.r10 = s.regs.r10 + BitVec.ofNat 64 header.length := by rw [cRegs]; exact bDst
  have cSrc : c.regs.rdx = start := by
    rw [cRegs]
    change b.regs.r8 + b.regs.r13 = _
    rw [header_r8 bRegs, header_r13 bRegs, aRegs]
    rfl
  have cLen : c.regs.rax.toNat = count := by
    rw [cRegs]
    change (b.regs.rax + 1#64).toNat = _
    rw [header_rax bRegs, BitVec.toNat_add, aCount]
    change ((count - 1) + 1) % 2 ^ 64 = count
    rw [show count - 1 + 1 = count by omega, Nat.mod_eq_of_lt (by omega : count < 2 ^ 64)]
  have cSaved : payloadSaved c.regs = payloadSaved s.regs := by
    rw [cRegs]
    change payloadSaved b.regs = _
    refine (payloadSaved_header bRegs).trans ?_
    rw [aRegs]
    rfl
  have sourceApart : DisjointSpans c.regs.rdx c.regs.r10 c.regs.rax.toNat := by
    rw [cSrc, cDst, cLen]
    intro i hi j hj
    rw [offset_add]
    exact sourceSeparate i hi _ (by omega)
  have outputSafe : ∀ j < c.regs.rax.toNat, ∀ i < 864,
      base + BitVec.ofNat 64 i ≠ c.regs.r10 + BitVec.ofNat 64 j := by
    rw [cLen, cDst]
    intro j hj i hi
    rw [offset_add]
    exact codeSeparate _ (by omega) _ hi
  obtain ⟨t, fourth, steps, copied, cost, tLive, tImage, tPC, _, _, tDst, body, tSaved, copiedTrace, bodyCoverage⟩ :=
    copy_payload cImage cLive cPC (linked_word_sites linkedWords) (linked_tail_sites linkedBytes)
      (by omega) (canon _ (by omega)) (canon _ (by omega)) (canon _ (by omega)) sourceApart outputSafe
  have bodyBytes : spanBytes c.mem c.regs.rdx c.regs.rax.toNat = spanBytes s.mem start count := by
    rw [cMem, cSrc, cLen]
    apply spanBytes_eq_of_reads
    intro i hi
    apply headWrite.outside
    rintro ⟨j, hj, same⟩
    exact sourceSeparate i hi j (by omega) same
  have bodyWrite := body.writeSpan
  rw [bodyBytes, cDst, cMem] at bodyWrite
  have combined := headWrite.append bodyWrite (by simp [spanBytes]; omega)
  have limitRetired : 3 + ((if a.regs.rax.toNat < 60 then 6 else if a.regs.rax.toNat < 256 then 8 else 7) +
      (2 + steps)) ≤ 8 * count + 17 := by
    rw [cLen] at cost
    split
    · omega
    · split <;> omega
  refine ⟨t, _, first ++ (second ++ (third ++ fourth)), measured.append (tagged.append (prepared.append copied)),
    limitRetired, tPC, tLive, tImage, tSaved.trans cSaved, ?_, combined, ?_, ?_⟩
  · rw [tDst, cDst, cLen, offset_add]
    simp [literalOutput, header, count, spanBytes]
  · have alloc : (literalOutput s).length = header.length + count := by
      simp [literalOutput, header, count, spanBytes]
    rw [alloc]
    rw [aRegs] at taggedTrace
    rw [cLen, cSrc, cDst] at copiedTrace
    have ignore {trace : List Access} (quiet : DataTrace (fun _ => False) (fun _ => False) trace) :
        DataTrace (ContainsByte start count) (ContainsByte s.regs.r10 (header.length + count)) trace :=
      quiet.weaken (fun _ bad => bad.elim) (fun _ bad => bad.elim)
    exact (ignore measuredTrace).append
      ((taggedTrace.weaken (fun _ bad => bad.elim) (fun _ touch => touch.widen (by omega))).append
        ((ignore preparedTrace).append
          (copiedTrace.weaken (fun _ touch => touch) (fun _ touch => touch.shiftInto (Nat.le_refl _)))))
  · rw [aRegs] at headerCoverage
    rw [cLen, cDst] at bodyCoverage
    have total : (literalOutput s).length = header.length + count := by
      simp [literalOutput, header, count, spanBytes]
    rw [total]
    exact (headerCoverage.append bodyCoverage.prepend).prepend

end Snappy.CompressBlock.X86_64

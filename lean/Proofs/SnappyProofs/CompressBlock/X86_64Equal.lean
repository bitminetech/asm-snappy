import SnappyProofs.CompressBlock.X86_64Functional

set_option maxRecDepth 32768

namespace Snappy.CompressBlock.X86_64

open X86

private theorem qword_agreement {a b : Mem} {p : Val}
    (same : a.readSize .q p = b.readSize .q p) {i : Nat} (inside : i < 8) :
    a.read (p + BitVec.ofNat 64 i) = b.read (p + BitVec.ofNat 64 i) := by
  change a.readN p 8 = b.readN p 8 at same
  rw [← Snappy.UncompressBlock.X86_64.readN_inside a p 8 i inside (by decide),
      ← Snappy.UncompressBlock.X86_64.readN_inside b p 8 i inside (by decide), same]

private theorem span_agreement {a b : Mem} {p : Val} {len : Nat}
    (same : spanBytes a p len = spanBytes b p len) {i : Nat} (inside : i < len) :
    a.read (p + BitVec.ofNat 64 i) = b.read (p + BitVec.ofNat 64 i) := by
  have equal := congrArg (fun bytes : List UInt8 => bytes[i]?) same
  have boundA : i < (spanBytes a p len).length := by simpa [spanBytes] using inside
  have boundB : i < (spanBytes b p len).length := by simpa [spanBytes] using inside
  rw [List.getElem?_eq_getElem boundA, List.getElem?_eq_getElem boundB] at equal
  have values := congrArg UInt8.toBitVec (Option.some.inj equal)
  simpa [spanBytes] using values

private theorem entry_known {out : Cpu → Extent} {a b : CallState} (ea : OwnedEntryWithin out a) (eb : OwnedEntryWithin out b)
    (pub : publicEq a b) : AgreeCells (InitialKnown a.cpu) a.cpu.mem b.cpu.mem := by
  obtain ⟨_, dst, slot, length, desc, source, _, sp, link, contents⟩ := pub
  have slots : a.cpu.regs.rdx = b.cpu.regs.rdx := ea.cursor.symm.trans (slot.trans eb.cursor)
  have counts : sourceLength a.cpu = sourceLength b.cpu :=
    BitVec.eq_of_toNat_eq (ea.length.symm.trans (length.trans eb.length))
  rintro loc (⟨i, inside, rfl⟩ | ⟨i, inside, rfl⟩ | ⟨i, inside, rfl⟩ | ⟨i, inside, rfl⟩)
  · change i < (sourceLength a.cpu).toNat at inside
    change a.cpu.mem.read (sourceBase a.cpu + BitVec.ofNat 64 i) = b.cpu.mem.read _
    rw [← source, ← length] at contents
    exact span_agreement contents (ea.length.symm ▸ inside)
  · change i < 16 at inside
    change a.cpu.mem.read (a.cpu.regs.rdi + BitVec.ofNat 64 i) = b.cpu.mem.read _
    by_cases first : i < 8
    · unfold sourceBase at source
      rw [← desc] at source
      exact qword_agreement source first
    · have converted : BitVec.ofNat 64 i = 8#64 + BitVec.ofNat 64 (i - 8) := by
        change BitVec.ofNat 64 i = BitVec.ofNat 64 8 + _
        rw [BitVec.ofNat_add_ofNat, Nat.add_sub_of_le (by omega : 8 ≤ i)]
      unfold sourceLength at counts
      rw [← desc] at counts
      simp only [converted, ← BitVec.add_assoc]
      exact qword_agreement counts (by omega : i - 8 < 8)
  · change i < 8 at inside
    have pointer := ea.output.symm.trans (dst.trans eb.output)
    unfold outputBase at pointer
    rw [← slots] at pointer
    exact qword_agreement pointer inside
  · change i < 8 at inside
    unfold callerTarget at link
    rw [← sp] at link
    exact qword_agreement link inside

private theorem entry_live {out : Cpu → Extent} {a b : CallState} (ea : OwnedEntryWithin out a) (eb : OwnedEntryWithin out b)
    (pub : publicEq a b) {site : Site} {next : Cpu} (step : Retirement a.code site a.cpu next) :
    CurrentPublic site a.cpu b.cpu := by
  have address := step.pc_at_site
  have atEntry : a.cpu.rip = a.code + 0#64 := by rw [ea.machine.atEntry, BitVec.add_zero]
  have same := congrArg BitVec.toNat ((BitVec.add_right_inj a.code).mp (atEntry.symm.trans address))
  have limit := siteBound step.linked
  have atZero : site.offset = 0 := by
    simp only [BitVec.toNat_ofNat] at same
    omega
  obtain ⟨_, _, slot, _, desc, _, table, sp, _, _⟩ := pub
  have slots : a.cpu.regs.rdx = b.cpu.regs.rdx := ea.cursor.symm.trans (slot.trans eb.cursor)
  unfold CurrentPublic
  rw [atZero, entry_live_dependencies]
  refine ⟨?_, by simp [AgreeFlag]⟩
  intro r needed
  cases r <;> simp [offsetUses, entry_live_dependencies, GPR.index, Regs.get] at needed ⊢
  all_goals first | assumption | (exfalso; exact (by decide +kernel : ¬ _) needed)

theorem call_relative_tight {a b u v : CallState} {n m : Nat} {first second : List Access}
    (ea : TightOwnedEntry a) (eb : TightOwnedEntry b) (pub : publicEq a b)
    (left : runs a u n first) (right : runs b v m second) :
    n = m ∧ first = second ∧ sameOutcome u v := by
  obtain ⟨final, bytes, steps, observed, actual, _, _, _, _, encoded, _, cursor, _, _, _,
      _, known, scopedRun, outputKnown, cursorKnown⟩ := compress_block_call_tight ea.machine
  obtain ⟨rfl, rfl, rfl⟩ := left.2.deterministic actual
  have other := right.2
  rw [← pub.1] at other
  have pcs := ea.machine.atEntry.trans (pub.1.trans eb.machine.atEntry.symm)
  obtain ⟨cost, trace, status, cells⟩ := scopedRun.replay other pcs (entry_live ea eb pub) (entry_known ea eb pub)
  have ua := left.1.2.2.1
  have va := right.1.2.2.1
  have uc := left.1.2.2.2.1
  have vc := right.1.2.2.2.1
  have ul := left.1.2.2.2.2
  have outputU : u.output = outputBase a.cpu := ua.symm.trans ea.output
  have outputV : v.output = outputBase a.cpu := va.symm.trans (pub.2.1.symm.trans ea.output)
  have cursorU : u.cursor = a.cpu.regs.rdx := uc.symm.trans ea.cursor
  have cursorV : v.cursor = a.cpu.regs.rdx := vc.symm.trans (pub.2.2.1.symm.trans ea.cursor)
  have sameSlot : u.cpu.mem.readSize .q a.cpu.regs.rdx = v.cpu.mem.readSize .q a.cpu.regs.rdx := by
    apply readWord_stable
    intro i inside
    exact cells _ (cursorKnown _ ⟨i, inside, rfl⟩)
  refine ⟨cost, trace, status, bytes.size, ?_, ?_, ?_, ?_⟩
  · have fits := encoded.1
    rw [callInput, inputView_size, ← ea.length, ul] at fits
    exact fits
  · rwa [cursorU, outputU]
  · rw [cursorV, outputV, ← sameSlot]
    exact cursor
  · rw [outputU, outputV]
    apply spanBytes_eq_of_reads
    intro i inside
    exact cells _ (outputKnown _ ⟨i, inside, rfl⟩)

theorem call_relative {a b u v : CallState} {n m : Nat} {first second : List Access}
    (ea : OwnedEntry a) (eb : OwnedEntry b) (pub : publicEq a b)
    (left : runs a u n first) (right : runs b v m second) :
    n = m ∧ first = second ∧ sameOutcome u v :=
  call_relative_tight ea.tight eb.tight pub left right

end Snappy.CompressBlock.X86_64

theorem X86_64.snappy_compress_block.equal : Snappy.CompressBlock.X86_64.expected where
  terminates := Snappy.CompressBlock.X86_64.call_terminates
  correct := Snappy.CompressBlock.X86_64.call_correct
  publicTrace ea eb pub a b :=
    let result := Snappy.CompressBlock.X86_64.call_relative ea eb pub a b
    ⟨result.1, result.2.1⟩
  isolated := Snappy.CompressBlock.X86_64.call_relative

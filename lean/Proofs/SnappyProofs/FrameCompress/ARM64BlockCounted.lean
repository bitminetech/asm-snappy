import SnappyProofs.FrameCompress.ARM64Counted

namespace Snappy.FrameCompress.ARM64

open Arm64

private theorem encoded_trace_append (left right : List Snappy.CompressBlock.ARM64.Access) :
    Encoder.trace (left ++ right) = Encoder.trace left ++ Encoder.trace right := by
  induction left with
  | nil => rfl
  | cons head tail ih => cases head <;> simp [Encoder.trace, ih]

theorem encoder_observation (before after : State) (op : Instr) :
    Encoder.trace (Snappy.CompressBlock.ARM64.observation before after op) =
      instructionAccess before op := by
  unfold Snappy.CompressBlock.ARM64.observation
  cases op <;> try rfl
  case ldp width signed _ _ address =>
    cases width <;> cases signed <;> rfl
  case stp width _ _ address =>
    cases width <;> rfl

private theorem encoder_word_retired {base callee : Addr} {s t : State} {op : Instr}
    (retired : Snappy.CompressBlock.ARM64.Retirement callee op s t) :
    Retired base s t (instructionAccess s op) := by
  have checked := encoder_no_system retired.index
  rw [retired.opcode] at checked
  obtain ⟨aligned, executable, bytes⟩ := retired.image retired.index
  have fetched : (program base).fetchMem s.mem s.pc = some op := by
    rw [retired.pc]
    change (if (callee + BitVec.ofNat 64 (4 * retired.index.val)).toNat % 4 ≠ 0 then none
      else if !(s.mem.canExec (callee + BitVec.ofNat 64 (4 * retired.index.val)) 4) then none
      else decode (s.mem.read32 (callee + BitVec.ofNat 64 (4 * retired.index.val)))) = some op
    rw [ite_eq_right (not_not_intro aligned)]
    simpa only [executable, Bool.not_true, Bool.false_eq_true, ite_false, bytes] using retired.opcode
  exact ⟨op, retired.running, fetched, (eval_encoder (base := base) (callee := callee) checked).trans retired.evaluated, rfl⟩

private theorem block_bounded {op : Instr} (allowed : Snappy.CompressBlock.ARM64.permitted op = true) :
    boundedOp op = true := by
  cases op <;> first | rfl | contradiction

private theorem retirement_bounded {base callee : Addr} {s t : State} {op : Instr}
    (retired : Snappy.CompressBlock.ARM64.Retirement callee op s t) :
    ∀ other, (program base).fetchMem s.mem s.pc = some other → boundedOp other = true := by
  obtain ⟨seen, _, exactWord, _, _⟩ := encoder_word_retired (base := base) retired
  have physical : decode Snappy.CompressBlock.Image.arm64Words[retired.index] = some seen := by
    obtain ⟨aligned, executable, bytes⟩ := retired.image retired.index
    rw [retired.pc] at exactWord
    change (if (callee + BitVec.ofNat 64 (4 * retired.index.val)).toNat % 4 ≠ 0 then none
      else if !(s.mem.canExec (callee + BitVec.ofNat 64 (4 * retired.index.val)) 4) then none
      else decode (s.mem.read32 (callee + BitVec.ofNat 64 (4 * retired.index.val)))) = some seen at exactWord
    rw [ite_eq_right (not_not_intro aligned), executable] at exactWord
    simpa only [Bool.not_true, Bool.false_eq_true, ite_false, bytes] using exactWord
  have decoded := Snappy.CompressBlock.ARM64.image_permitted retired.index
  rw [physical] at decoded
  intro other fetched
  cases Option.some.inj (fetched.symm.trans exactWord)
  exact block_bounded decoded

theorem encoder_counted {base callee : Addr} {inside : Addr → Prop} {s t : State} {n : Nat}
    {trace : List Snappy.CompressBlock.ARM64.Access}
    (code : ∀ i : Fin Snappy.CompressBlock.Image.arm64Words.length,
      inside (callee + BitVec.ofNat 64 (4 * i.val)))
    (run : Snappy.CompressBlock.ARM64.Invocation callee s t n trace) :
    Counted base inside s t n (Encoder.trace trace) := by
  induction run with
  | returned last =>
    rw [encoder_observation]
    simpa only [List.append_nil] using Counted.more (last.pc ▸ code last.index)
      (encoder_word_retired (base := base) last) (retirement_bounded last) Counted.done
  | executed first _ _ finish =>
    rw [encoded_trace_append, encoder_observation]
    exact .more (first.pc ▸ code first.index) (encoder_word_retired first) (retirement_bounded first) finish

end Snappy.FrameCompress.ARM64

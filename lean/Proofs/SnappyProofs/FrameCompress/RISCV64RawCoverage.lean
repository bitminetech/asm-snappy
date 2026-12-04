import SnappyProofs.CompressBlock.RISCV64Verified

noncomputable section

set_option maxRecDepth 35000

namespace Snappy.FrameCompress.RISCV64
open LeanRV64D SnappyProofs.RISCV64Scalar
open Snappy.Compress.RISCV64.Encoder
open Snappy.CompressBlock.RISCV64
open Snappy.ReadLength.RISCV64 (Event site)
open Snappy.UncompressBlock.RISCV64 (Covers)
open EthLib.Networking.Snappy

def WritesSpan (trace : List Event) (address : Addr) (size : Nat) : Prop :=
  ∀ i < size, Covers trace (address + BitVec.ofNat 64 i)

theorem WritesSpan.prepend {trace : List Event} {base : Addr} {size : Nat} {before : List Event}
    (span : WritesSpan trace base size) : WritesSpan (before ++ trace) base size := fun i inside => (span i inside).prepend

theorem WritesSpan.extend {trace : List Event} {base : Addr} {size : Nat} {after : List Event}
    (span : WritesSpan trace base size) : WritesSpan (trace ++ after) base size := fun i inside => (span i inside).extend

theorem WritesSpan.join {a b : List Event} {base : Addr} {n m : Nat}
    (first : WritesSpan a base n) (last : WritesSpan b (base + BitVec.ofNat 64 n) m) :
    WritesSpan (a ++ b) base (n + m) := by
  intro i inside
  by_cases head : i < n
  · exact (first i head).extend
  · have atTail := (last (i - n) (by omega)).prepend (earlier := a)
    rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat, show n + (i - n) = i by omega] at atTail
    exact atTail

private theorem coverLane {trace : List Event} {code dest : Addr} {offset size : Nat}
    (member : site code offset size [⟨.write,dest,1⟩] ∈ trace) : Covers trace dest := by
  refine ⟨_, member, ⟨.write,dest,1⟩, ?_, rfl, 0, by change 0 < 1; decide, ?_⟩
  · exact List.mem_append_right _ (List.mem_singleton_self _)
  · simp

private theorem rawCopyRange (start : Call) (loop : LiteralLoop) (count source dest : Nat) :
    WritesSpan (copyRangeEvents start loop count source dest) (start.target + BitVec.ofNat 64 dest) count := by
  induction count generalizing source dest with
  | zero => intro i small; omega
  | succ count ih =>
    intro i inside
    rw [copyRangeEvents]
    cases i with
    | zero =>
      change Covers _ (_ + 0#64)
      rw [BitVec.add_zero]
      apply Covers.extend
      exact coverLane (offset := loop.offset + 8) (size := 4) (code := start.code)
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
    | succ i =>
      have h := (ih (source + 1) (dest + 1) i (by omega)).prepend
        (earlier := copyByteTrace start.code loop (start.source + BitVec.ofNat 64 source) (start.target + BitVec.ofNat 64 dest))
      rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat, show dest + 1 + i = dest + (i + 1) by omega] at h
      rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat]
      exact h

private theorem shortCover (code : Addr) (loop : LiteralLoop) (dest : Addr) :
    WritesSpan (shortHeaderTrace code loop dest) dest 1 := by
  intro i small
  have first : i = 0 := by omega
  subst i
  change Covers _ (_ + 0#64)
  rw [BitVec.add_zero]
  apply coverLane (code := code) (offset := loop.header + 18) (size := 4)
  simp [shortHeaderTrace]

private theorem wideCover (code : Addr) (loop : LiteralLoop) (dest : Addr) (long : Bool) :
    WritesSpan (wideHeaderTrace code loop long dest) dest (wideWidth long) := by
  intro i inside
  have first : Covers (wideStoreTrace code loop long dest) dest :=
    coverLane (code := code) (offset := wideTagOffset loop long + 4) (size := 4) (by simp [wideStoreTrace])
  have second : Covers (wideStoreTrace code loop long dest) (dest + 1#64) :=
    coverLane (code := code) (offset := wideTagOffset loop long + 8) (size := 4) (by simp [wideStoreTrace])
  unfold wideWidth at inside
  unfold wideHeaderTrace
  have lanes : i = 0 ∨ i = 1 ∨ i = 2 := by cases long <;> simp at inside <;> omega
  rcases lanes with rfl | rfl | rfl
  · simpa using first.extend.prepend
  · exact second.extend.prepend
  · cases long
    · simp at inside
    · have third : Covers (wideFinishTrace code loop true dest) (dest + 2#64) :=
        coverLane (code := code) (offset := loop.header + 66) (size := 4) (by simp [wideFinishTrace])
      exact third.extend.prepend.prepend

private theorem rawLiteralCover (start : Call) (loop : LiteralLoop) (lo hi dest : Nat) :
    WritesSpan (literalRunTrace start loop lo hi dest) (start.target + BitVec.ofNat 64 dest)
      (literalWidth (hi - lo) + (hi - lo)) := by
  unfold literalRunTrace
  apply WritesSpan.join
  · unfold literalHeaderEvents literalWidth
    split
    · exact shortCover _ _ _
    · exact wideCover _ _ _ _
  · rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat]
    exact rawCopyRange start loop _ _ _

private theorem twoCover (start : Call) (code : CopyTwoCode) (dest : Addr) :
    WritesSpan (copyTwoTrace start code dest) dest 3 := by
  intro i small
  have lanes : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  rcases lanes with rfl | rfl | rfl
  · change Covers _ (_ + 0#64)
    rw [BitVec.add_zero]
    exact coverLane (code := start.code) (offset := code.offset) (size := 4) (by simp [copyTwoTrace])
  · exact coverLane (code := start.code) (offset := code.offset + 4) (size := 4) (by simp [copyTwoTrace])
  · exact coverLane (code := start.code) (offset := code.offset + 12) (size := 4) (by simp [copyTwoTrace])

private theorem chunkCover (start : Call) (gate : CopyGate) (dest : Addr) : WritesSpan (chunkTrace start gate dest) dest 3 := by
  unfold chunkTrace
  exact (twoCover start gate.tags dest).extend.prepend (before := [_])

private theorem finalCover (start : Call) (length distance : Nat) (dst : Addr) (minimum : 4 ≤ length) :
    WritesSpan (lastCopyTrace start length distance dst) dst (copyElement distance length).length := by
  unfold lastCopyTrace copyElement
  by_cases short : length < 12 ∧ distance < 2048
  · have choose : 4 ≤ length ∧ length ≤ 11 ∧ distance < copyOneOffsetBound := by
      change 4 ≤ length ∧ length ≤ 11 ∧ distance < 2048
      omega
    rw [ite_eq_left short, ite_eq_left choose]
    apply WritesSpan.prepend
    unfold finalOneTrace
    apply WritesSpan.prepend
    intro i lane
    change i < 2 at lane
    have split : i = 0 ∨ i = 1 := by omega
    rcases split with rfl | rfl
    · change Covers _ (_ + 0#64)
      rw [BitVec.add_zero]
      exact coverLane (code := start.code) (offset := 554) (size := 4) (by simp [copyOneStoreTrace])
    · exact coverLane (code := start.code) (offset := 558) (size := 4) (by simp [copyOneStoreTrace])
  · have choose : ¬(4 ≤ length ∧ length ≤ 11 ∧ distance < copyOneOffsetBound) := by
      change ¬(4 ≤ length ∧ length ≤ 11 ∧ distance < 2048)
      omega
    rw [ite_eq_right short, ite_eq_right choose]
    apply WritesSpan.prepend
    unfold finalTwoTrace
    apply WritesSpan.prepend
    exact twoCover _ _ _

theorem copiesCoverage (start : Call) (distance length dest : Nat) (minimum : 4 ≤ length) :
    WritesSpan (copiesTrace start distance length dest) (start.target + BitVec.ofNat 64 dest)
      (copiesBytes distance length).length := by
  rw [copiesTrace]
  apply WritesSpan.prepend
  by_cases full : 68 ≤ length
  · simp only [dite_eq_left full, copiesBytes_chunk _ _ full, List.length_append]
    apply WritesSpan.join (chunkCover start .chunk _)
    rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat]
    exact copiesCoverage start distance (length - 64) (dest + 3) (by omega)
  · simp only [dite_eq_right full, remainderTrace]
    apply WritesSpan.prepend
    by_cases split : 64 < length
    · rw [ite_eq_left split, copiesBytes_split distance length split (by omega), List.length_append,
        copiesBytes_final _ _ (by omega) (by omega)]
      apply WritesSpan.join (chunkCover start .split _)
      rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat]
      exact finalCover _ _ _ _ (by omega)
    · rw [ite_eq_right split, copiesBytes_final _ _ (by omega) (by omega)]
      exact finalCover _ _ _ _ (by omega)
termination_by length
decreasing_by omega

private theorem literalExtension (start : Call) (loop : LiteralLoop) (emitted : ByteArray)
    (lo hi : Nat) (inputBound : start.input.length ≤ 65536) (fits : hi ≤ start.input.length) {past : List Event}
    (known : WritesSpan past start.target emitted.size) :
    WritesSpan (past ++ (if lo < hi then literalRunTrace start loop lo hi emitted.size else [])) start.target
      (emitLiteral emitted start.input.toByteArray lo hi).size := by
  by_cases positive : lo < hi
  · rw [ite_eq_left positive, emitLiteralSize (start := start) emitted positive fits, literal,
      List.length_append, literalSlice_length start fits, headerWidth_eq (by omega) (by omega)]
    exact known.join (rawLiteralCover start loop lo hi emitted.size)
  · rw [ite_eq_right positive, emitLiteral, ite_eq_right positive, List.append_nil]
    exact known

theorem BodyPlan.coverage {start : Call} {level pending : Nat} {emitted final : ByteArray}
    {mode : BodyMode} {memory : Memory} {trace past : List Event}
    (body : BodyPlan start level pending emitted mode memory final trace)
    (inputBound : start.input.length ≤ 65536) (prior : WritesSpan past start.target emitted.size) :
    WritesSpan (past ++ trace) start.target final.size := by
  induction body generalizing past with
  | @suffix pending emitted mode before after first dispatch =>
    have extended := literalExtension start .suffix emitted pending start.input.length inputBound (Nat.le_refl _)
      (prior.extend (after := first ++ suffixGateTrace start.code))
    unfold suffixTrace suffixEncoded
    by_cases more : pending < start.input.length
    · simp only [ite_eq_left more] at extended ⊢
      simpa only [List.append_assoc] using extended.extend (after := suffixFinishTrace start.code)
    · simp only [ite_eq_right more, List.append_nil] at extended ⊢
      simpa only [List.append_assoc] using extended
  | @matched pending emitted mode before first position candidate length roundTrace hitState afterRound encoded restTrace
      dispatch preceding round rest ih =>
    obtain ⟨x,y,middle,matched,issued⟩ := round.planned
    let matchedBytes := matchLiteralBytes start emitted pending position
    have literalBytes : WritesSpan ((past ++ first) ++ matchLiteralTrace start emitted pending position)
        start.target matchedBytes.size :=
      literalExtension start .beforeMatch emitted pending position inputBound (by have := round.fits; omega) prior.extend
    have copy := copiesCoverage start (position - candidate) length matchedBytes.size round.minLength
    have more := (literalBytes.extend (after := middle)).join copy
    have covered : WritesSpan (past ++ ((first ++ roundTrace) ++ resumedTrace start level (position + length) afterRound.memory))
        start.target (roundEncoded start emitted pending position candidate length).size := by
      rw [issued, roundEncoded, emitCopiesSize]
      simpa only [List.append_assoc] using more.extend (after := resumedTrace start level (position + length) afterRound.memory)
    simpa only [List.append_assoc] using ih covered

private theorem smallCoverage (start : Call) : WritesSpan (smallTrace start) start.target (smallEncoding start.input).size := by
  unfold smallTrace
  rw [smallEncoding_size]
  by_cases empty : start.input.length = 0
  · have nil : start.input = [] := List.length_eq_zero_iff.mp empty
    simp only [nil, List.isEmpty_nil, ite_true]
    intro i none
    omega
  · have nonempty : start.input.isEmpty = false := by cases h : start.input <;> simp_all
    simp only [ite_eq_right empty, nonempty, Bool.false_eq_true, ite_false]
    have first := shortCover start.code .small start.target
    have tail := rawCopyRange start .small start.input.length 0 1
    have all := first.join tail
    rw [Nat.add_comm]
    exact all.prepend (before := [site start.code 918 4, site start.code 922 2, site start.code 924 2])

theorem rawCoverage {start : Call} (entry : Entry image start) {after : RegisterMachine} {view : CPU}
    {mem : Memory} {bytes : ByteArray} {trace : List Event}
    (actual : Result image start after view mem bytes trace) : WritesSpan trace start.target bytes.size := by
  obtain ⟨final, expected, exactTrace, done⟩ := compressBlockCall entry
  have replay : Result image start final.machine final.cpu final.memory expected exactTrace :=
    ⟨done.ran, done.returned, final.registers, final.ram, final.system, final.permissions, done.abi,
      done.status, done.published, done.correct, done.tight, done.contents, done.outside, done.cost,
      final.completedScope entry done.ran done.returned, done.owns⟩
  have same : PublicEq start start := ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  obtain ⟨paths, values⟩ := verified.publicOutcome start start entry entry same actual replay
  rw [paths, values]
  obtain ⟨bodyTrace, plan, exactRun⟩ := done.plan
  rw [exactRun]
  apply WritesSpan.extend
  cases plan with
  | small =>
    exact (smallCoverage start).prepend (before := [site start.code 40 4]) |>.prepend
  | @large _ _ initTrace _ _ _ _ _ body =>
    have nothing : WritesSpan ((prologueTrace start ++ inputTrace start) ++ initTrace) start.target ByteArray.empty.size := by
      intro i impossible
      exact False.elim (Nat.not_lt_zero _ impossible)
    simpa only [List.append_assoc] using BodyPlan.coverage body entry.count nothing

end Snappy.FrameCompress.RISCV64

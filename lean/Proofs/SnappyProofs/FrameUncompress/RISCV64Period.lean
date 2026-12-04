import SnappyProofs.FrameUncompress.RISCV64Body

noncomputable section

namespace Snappy.FrameUncompress.RISCV64

open Snappy.ReadLength.RISCV64 (Event)
open SnappyProofs.RISCV64Scalar
open SnappyReference

def periodResult (start : Invocation) (after : Cursor start) (used : Nat) (out : ByteArray) (trace : List Event) : Prop :=
  match nextChunk (start.place.length - out.size) (decide (used = 0)) (remaining start.place.bytes used) with
  | .error why => trace.length ≤ 18 + periodCost start.place * (remaining start.place.bytes used).length +
      18 * (start.place.length - out.size) ∧ Rejected start after why
  | .ok packet => trace.length ≤ periodCost start.place * packet.consumed + 18 * packet.length ∧
      (⟨packet.decoded.toArray⟩ : ByteArray).size = packet.length ∧ packet.tail = remaining start.place.bytes (used + packet.consumed) ∧
      LoopReady start after (used + packet.consumed) (out ++ ⟨packet.decoded.toArray⟩)

private theorem headerGateCost (p : Placement) (used produced : Nat) :
    (gateTrace p used produced).length ≤ 5 := by
  unfold gateTrace
  simp only [List.length_append, List.length_cons, List.length_nil]
  split
  · decide
  · split <;> simp only [List.length_append, List.length_cons, List.length_nil] <;> omega

private theorem frontCost (p : Placement) (used produced : Nat) (tag : UInt8) (size : Nat) :
    (frontTrace p used produced tag size).length ≤ 32 := by
  have limit := headerGateCost p used produced
  unfold frontTrace
  rw [List.length_append]
  split
  · change (gateTrace p used produced).length + 0 ≤ _
    omega
  · have dispatch : (dispatchEvents p tag).length ≤ 6 := by
      unfold dispatchEvents
      simp only [List.length_append, List.length_cons, List.length_nil]
      split
      · decide
      · split <;> simp only [List.length_append, List.length_cons, List.length_nil] <;> omega
    have envelope : (envelopeEvents p used size).length ≤ 4 := by
      unfold envelopeEvents
      simp only [List.length_append, List.length_cons, List.length_nil]
      split <;> simp only [List.length_cons, List.length_nil] <;> omega
    have first : (firstTagEvents p used).length ≤ 3 := by
      unfold firstTagEvents
      simp only [List.length_append, List.length_cons, List.length_nil]
      split <;> simp only [List.length_cons, List.length_nil] <;> omega
    simp only [List.length_append]
    split
    · change _ + (8 + _ + 0) ≤ _
      omega
    · simp only [List.length_append]
      split
      · change _ + (8 + _ + (3 + 0)) ≤ _
        omega
      · rw [List.length_append]
        split
        · change _ + (8 + _ + (3 + (_ + 0))) ≤ _
          omega
        · change _ + (8 + _ + (3 + (_ + _))) ≤ _
          omega

private theorem smallPeriod {start : Invocation} (entry : Entry start)
    {before : Cursor start} {used : Nat} {out : ByteArray}
    (ready : LoopReady start before used out) (needs : out.size < start.place.length)
    (short : (remaining start.place.bytes used).length < 4)
    (reference : nextChunk (start.place.length - out.size) (decide (used = 0))
      (remaining start.place.bytes used) = .error .truncated)
    (schedule : chunkSchedule start.place used out = gateTrace start.place used out.size) :
    ∃ after : Cursor start, Path start.place.code (chunkSchedule start.place used out) before.machine after.machine ∧
      (∀ past, Owned start.place past (chunkSchedule start.place used out)) ∧
      periodResult start after used out (chunkSchedule start.place used out) := by
  obtain ⟨after, path, checked, memory⟩ := gateReplay entry before ready.regs
  have shortBytes : start.place.bytes.size < used + 4 := by
    rw [remainingSize] at short
    omega
  have pc : after.cpu.pc = start.place.code + 470#64 := by
    simpa only [gateTarget, ite_eq_right (Nat.ne_of_lt needs), ite_eq_left shortBytes] using checked.atTarget
  have kept := frontKept ready.kept (fun r a b c _ _ => checked.preserved r a b c)
  refine ⟨after, schedule.symm ▸ path, fun past => schedule.symm ▸ gateOwned entry used out.size past, ?_⟩
  unfold periodResult
  rw [reference, schedule]
  exact ⟨by have := headerGateCost start.place used out.size; omega,
    ⟨⟨(checked.preserved 2 (by decide) (by decide) (by decide)).trans ready.regs.stack,
      memory.symm ▸ ready.frame, kept⟩, pc, by decide, memory.symm ▸ ready.capacity⟩⟩

private theorem periodRefusal {start : Invocation}
    {origin after : Cursor start} {used width : Nat} {out : ByteArray} {tag : UInt8} {why : Refusal}
    (ready : LoopReady start origin used out) (front : FrontReady start origin after used out.size tag width)
    (four : 4 ≤ (remaining start.place.bytes used).length)
    (schedule : chunkSchedule start.place used out = frontTrace start.place used out.size tag width)
    (reference : nextChunk (start.place.length - out.size) (decide (used = 0))
      (remaining start.place.bytes used) = .error why)
    (pc : after.cpu.pc = start.place.code + BitVec.ofNat 64 (refusalOffset why))
    (supported : why ≠ .tooLarge) :
    periodResult start after used out (chunkSchedule start.place used out) := by
  unfold periodResult
  rw [reference, schedule]
  have cost := frontCost start.place used out.size tag width
  have plenty : 850 ≤ periodCost start.place := by unfold periodCost; omega
  have supply : 850 * 4 ≤ periodCost start.place * (remaining start.place.bytes used).length :=
    Nat.mul_le_mul plenty four
  have sp := (LoopRegs.ofFront front.registers).sp.trans ready.regs.stack
  exact ⟨by omega, ⟨⟨sp, front.memory.symm ▸ ready.frame, frontKept ready.kept front.registers⟩, pc,
    supported, front.memory.symm ▸ ready.capacity⟩⟩

private theorem bodyCostPeriod (p : Placement) (width quota : Nat) (answer : Except Refusal ByteArray) :
    32 + bodyCost p width quota answer ≤ periodCost p * (4 + width) + 18 * answerCharge quota answer := by
  let base := 7 * p.bytes.size + 7 * p.length + 44
  have period : base ≤ periodCost p := by unfold base periodCost; omega
  have extra : 252 ≤ periodCost p * 4 := by unfold periodCost; omega
  have scaled : width * base ≤ periodCost p * width := by
    rw [Nat.mul_comm width base]
    exact Nat.mul_le_mul_right width period
  rw [Nat.mul_add]
  unfold bodyCost
  change 32 + (width * base + 11 * answerCharge quota answer + 220) ≤ _
  omega

set_option maxRecDepth 22000 in
set_option maxHeartbeats 10000000 in
private theorem longPeriod {start : Invocation} (entry : Entry start)
    {before : Cursor start} {used : Nat} {out : ByteArray}
    (ready : LoopReady start before used out) (needs : out.size < start.place.length)
    {tag a b c : UInt8} {rest : List UInt8}
    (stream : remaining start.place.bytes used = tag :: a :: b :: c :: rest)
    (reader : SnappyProofs.Equal Snappy.ReadLength.RISCV64.contract)
    (block : SnappyProofs.Equal blockExpected) :
    ∃ after : Cursor start, Path start.place.code (chunkSchedule start.place used out) before.machine after.machine ∧
      (∀ past, Owned start.place past (chunkSchedule start.place used out)) ∧
      periodResult start after used out (chunkSchedule start.place used out) := by
  let p := start.place
  let width := (widthWord a b c).toNat
  let trace := frontTrace p used out.size tag width
  have headerSize := remainingSize p.bytes used
  have size : (remaining p.bytes used).length = rest.length + 4 := by
    rw [stream]
    rfl
  have four : 4 ≤ (remaining p.bytes used).length := by omega
  have headerFull : ¬p.bytes.size < used + 4 := by omega
  obtain ⟨front, path, frontReady⟩ := chunkFront entry before ready.regs stream
  have listed : remaining p.bytes used = tag :: a :: b :: c :: rest := stream
  have reference := nextChunkNative (p := p) (old := out) listed
  dsimp only at reference
  have scheduled : chunkSchedule p used out = trace ++
      if (used = 0 ∧ tag.toNat ≠ 255) ∨ unsupportedTag tag ∨ p.bytes.size < used + 4 + width then []
      else dispatchedTrace p used width out tag := by rw [chunkSchedule, listed]
  have pc := frontReady.pc
  unfold frontPC at pc
  rw [ite_eq_right (Nat.ne_of_lt needs), ite_eq_right headerFull] at pc
  have frontOwns (past : List Event) : Owned p past trace := frontOwned entry _ _ _ _ past
  by_cases missing : used = 0 ∧ tag.toNat ≠ 255
  · have shortTrace : chunkSchedule p used out = trace := by
      rw [scheduled, ite_eq_left (Or.inl missing), List.append_nil]
    have error : nextChunk (p.length - out.size) (decide (used = 0)) (remaining p.bytes used) = .error .streamIdentifier :=
      reference.trans (ite_eq_left missing)
    rw [ite_eq_left missing] at pc
    exact ⟨front, shortTrace.symm ▸ path, fun past => shortTrace.symm ▸ frontOwns past,
      periodRefusal ready frontReady four shortTrace error pc (by decide)⟩
  · rw [ite_eq_right missing] at pc
    by_cases reserved : unsupportedTag tag
    · have shortTrace : chunkSchedule p used out = trace := by
        simp only [scheduled, missing, reserved, true_or, false_or, ite_true, List.append_nil]
      have error : nextChunk (p.length - out.size) (decide (used = 0)) (remaining p.bytes used) = .error .unskippableChunk :=
        reference.trans ((ite_eq_right missing).trans (ite_eq_left reserved))
      rw [ite_eq_left reserved] at pc
      exact ⟨front, shortTrace.symm ▸ path, fun past => shortTrace.symm ▸ frontOwns past,
        periodRefusal ready frontReady four shortTrace error pc (by decide)⟩
    · rw [ite_eq_right reserved] at pc
      by_cases short : p.bytes.size < used + 4 + width
      · have shortTrace : chunkSchedule p used out = trace := by
          simp only [scheduled, missing, reserved, short, false_or, ite_true, List.append_nil]
        have error : nextChunk (p.length - out.size) (decide (used = 0)) (remaining p.bytes used) = .error .truncated :=
          reference.trans ((ite_eq_right missing).trans ((ite_eq_right reserved).trans (ite_eq_left short)))
        rw [ite_eq_left short] at pc
        exact ⟨front, shortTrace.symm ▸ path, fun past => shortTrace.symm ▸ frontOwns past,
          periodRefusal ready frontReady four shortTrace error pc (by decide)⟩
      · have fits : used + 4 + width ≤ p.bytes.size := Nat.le_of_not_gt short
        have bound := frontCost p used out.size tag width
        let body := dispatchedTrace p used width out tag
        have schedule : chunkSchedule p used out = trace ++ body := by
          simp only [scheduled, missing, reserved, short, false_or, ite_false]
          rfl
        obtain ⟨after, restPath, owns, done, cost⟩ :=
          replayBody entry ready frontReady needs fits missing reserved reader block trace
        have arbitrary (past : List Event) : Owned p (past ++ trace) body :=
          ⟨owns.1, owns.2.enlarge (fun _ h => h)⟩
        refine ⟨after, schedule.symm ▸ path.append restPath, fun prior => schedule.symm ▸ (frontOwns prior).append (arbitrary prior), ?_⟩
        unfold periodResult
        rw [schedule]
        have matchRef : nextChunk (p.length - out.size) (decide (used = 0)) (remaining p.bytes used) =
            (bodyAnswer p used width out tag).map (fun bytes =>
              ⟨bytes.size, bytes.data.toList, 4 + width, remaining p.bytes (used + 4 + width)⟩) :=
          reference.trans ((ite_eq_right missing).trans ((ite_eq_right reserved).trans (ite_eq_right short)))
        rw [matchRef]
        have time := bodyCostPeriod p width (phaseQuota p out) (bodyAnswer p used width out tag)
        have joined : (trace ++ body).length ≤ periodCost p * (4 + width) +
            18 * answerCharge (phaseQuota p out) (bodyAnswer p used width out tag) := by
          rw [List.length_append]
          exact Nat.le_trans (Nat.add_le_add bound cost) time
        change AfterBody start after (used + 4 + width) out (bodyAnswer p used width out tag) at done
        cases result : bodyAnswer p used width out tag with
        | error why =>
          simp only [result, Except.map, answerCharge] at joined ⊢
          have planned : periodCost p * (4 + width) ≤ periodCost p * (remaining p.bytes used).length :=
            Nat.mul_le_mul_left _ (by omega)
          rw [result] at done
          refine ⟨?_, done⟩
          change (trace ++ body).length ≤ 18 + periodCost p * (remaining p.bytes used).length + 18 * phaseQuota p out
          exact Nat.le_trans joined (by omega)
        | ok bytes =>
          simp only [result, Except.map, answerCharge] at joined ⊢
          have atBytes : (⟨bytes.data.toList.toArray⟩ : ByteArray) = bytes := by cases bytes; simp
          rw [atBytes, ← Nat.add_assoc]
          rw [result] at done
          exact ⟨joined, trivial, rfl, done⟩

theorem replayPeriod {start : Invocation} (entry : Entry start) {before : Cursor start}
    {used : Nat} {out : ByteArray} (ready : LoopReady start before used out) (needs : out.size < start.place.length)
    (reader : SnappyProofs.Equal Snappy.ReadLength.RISCV64.contract)
    (block : SnappyProofs.Equal blockExpected) :
    ∃ after : Cursor start, Path start.place.code (chunkSchedule start.place used out) before.machine after.machine ∧
      (∀ past, Owned start.place past (chunkSchedule start.place used out)) ∧
      periodResult start after used out (chunkSchedule start.place used out) := by
  cases stream : remaining start.place.bytes used with
  | nil => exact smallPeriod entry ready needs (by simp [stream]) (by rw [stream]; rfl) (by rw [chunkSchedule, stream])
  | cons tag rest =>
    cases rest with
    | nil => exact smallPeriod entry ready needs (by simp [stream]) (by rw [stream]; rfl) (by rw [chunkSchedule, stream])
    | cons a rest =>
      cases rest with
      | nil => exact smallPeriod entry ready needs (by simp [stream]) (by rw [stream]; rfl) (by rw [chunkSchedule, stream])
      | cons b rest =>
        cases rest with
        | nil => exact smallPeriod entry ready needs (by simp [stream]) (by rw [stream]; rfl) (by rw [chunkSchedule, stream])
        | cons c rest => exact longPeriod entry ready needs stream reader block

end Snappy.FrameUncompress.RISCV64
